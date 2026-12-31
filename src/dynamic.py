import re, shutil
from utils import settings
from utils.smt import *

import utils.common as CM
from utils import settings
import solver as DS
from solver import *
from z3 import *

mlog = CM.getLogger(__name__, settings.logger_level)


class DynamicAnalysis(object):
    def __init__(self, config):
        self.inp = config.inp
        self.source = config.src_instr
        self.invarsf = config.invarsf
        self.invars_refine = config.invars_refine
        self.vtracef = config.vtracef
        self.vtrace_genf = config.vtrace_genf
        self.vtrace_cexf = config.vtrace_cexf
        self.vtrace_negf = config.vtrace_negf
        self.vtrace_joinf = config.vtrace_joinf
        self.ref_case = ""

        
         
    def run_trace(self, trace_file):
        vtrace_cmd = settings.Dynamic.vtrace_run(trace_file, self.invarsf)
        # mlog.info(f'------run DIG dynamic on vtrace file:------') 
        CM.run_cmd(vtrace_cmd)
        
    def run_source(self):
        if settings.bv:
            self.source = self.inp
        source_cmd = settings.Dynamic.source_run(self.source, self.invarsf, self.vtracef)
        # mlog.info(f'------run DIG dynamic with source file:-------')
        CM.run_cmd(source_cmd)

        
    def init_invars(self, invs_list, nla_ou): 
        fw = open(self.invars_refine, 'w')
        for loc_str, invars in invs_list:
            if 'vtrace_if_' in loc_str:
                loc_if = re.findall(r'\d+', loc_str)[0]
                (nla, if_ou, else_ou) = nla_ou[loc_if]
                if_ou = [DynSolver.parse(inv) for inv in invars]
                nla_ou[loc_if] = (nla, if_ou, else_ou)
            if 'vtrace_else_' in loc_str:
                loc_else = re.findall(r'\d+', loc_str)[0]
                (nla, if_ou, else_ou) = nla_ou[loc_else]
                else_ou = [DynSolver.parse(inv) for inv in invars]
                nla_ou[loc_else] = (nla, if_ou, else_ou)

        ''' writing invars formula back to C string .inv file
        '''           
        for loc, (nla, if_ou, else_ou) in nla_ou.items():
            loc_if = 'vtrace_if_'+ loc
            loc_else = 'vtrace_else_'+ loc
            # if_ou, else_ou = list(set(if_ou).difference(else_ou)), list(set(else_ou).difference(if_ou))
            if_ou, else_ou = DynSolver.remove_identical(if_ou, else_ou)
            mlog.debug(f'removed equal formulae: \n if, {if_ou} \n else, {else_ou}')
            # if_ou = DynSolver.simp_eqs(if_ou)
            # else_ou = DynSolver.simp_eqs(else_ou)
            # if_ou = DynSolver.rm_weak(if_ou)
            # else_ou = DynSolver.rm_weak(else_ou)
            # mlog.debug(f'weaker formulae: \n if, {if_ou} \n else, {else_ou}')
            
            if not settings.init_ou:
                ou_core_if, ou_core_else = DynSolver.unsatcore_ou(if_ou, else_ou)
                if ou_core_if and ou_core_else:
                    mlog.info(f'unsatcore found for initial mapping:\n if:{ou_core_if}\nelse:{ou_core_else}')
                    if_ou, else_ou = (ou_core_if, ou_core_else)
                    nla_ou[loc] = (nla, ou_core_if, ou_core_else)
                else:
                    nla_ou[loc] = (nla, if_ou, else_ou)

            nla_vars = set(str(v) for v in get_vars(nla))
            if_vars = set()
            for inv in if_ou:
                if_vars.update(str(v) for v in get_vars(inv))
            if not if_vars.intersection(nla_vars) and else_ou:
                else_nla_bounds = [inv for inv in else_ou
                                   if set(str(v) for v in get_vars(inv)).issubset(nla_vars)]
                if else_nla_bounds:
                    if_ou = [Not(and_list(else_nla_bounds))]
                    else_ou = else_nla_bounds
                    nla_ou[loc] = (nla, if_ou, else_ou)
                    mlog.info(f'nla-var negation mapping:\n if:{if_ou}\nelse:{else_ou}')

            if_ou_str = list(map(lambda inv: Z3.to_string(inv), if_ou))
            else_ou_str = list(map(lambda inv: Z3.to_string(inv), else_ou))
            fw.writelines(loc_if+';'+' && '.join(if_ou_str)+'\n')
            fw.writelines(loc_else+';'+' && '.join(else_ou_str)+'\n')
         
        mlog.info(f'initial OU mapping: \n {nla_ou}')
        fw.close()            

    def read_inv_file(self, inv_file):
        with open(inv_file, 'r') as f:
            invs_list = []
            for line in f:
                invars = []
                iterms = re.split(";", line.rstrip('\n'))
                for inv in iterms[1:]:
                    inv = inv.strip()
                    if inv and inv[-1] == "1":
                        invars.append(inv[:-1].strip())
                invs_list.append((iterms[0].strip(), invars))
        mlog.info(f'read initial invariants from file: {inv_file}')
        return invs_list

    def get_invars(self):
        try:
            fr = open(self.invarsf, "r")
        except IOError:
            mlog.error(f'dynamic analysis(DIG) returns no invariants: {self.invarsf}')
            sys.exit()
            
        invs_list = []
        for line in fr:
            # mlog.debug(f'------read invariant files (dig run): \n {line}')
            invars=[]
            iterms = re.split(";", line.rstrip('\n'))
            for inv in iterms[1:]:
                if inv[-1] == "1":
                    invars.append(inv[:-1].strip())
            invs_list.append((iterms[0].strip(),invars))
        fr.close()
        if invs_list:
            return invs_list
        else:
            return False

    def replace_invarsf(self, vtrace_name, vtrace_list):
        fr = open(self.invars_refine, 'r')
        static_invars = fr.readlines()
        fr.close()
        fw = open(self.invars_refine, 'w+')
    
        for line in static_invars:
            if vtrace_name in line:
                fw.writelines(vtrace_name + ';' + ' && '.join(vtrace_list)+'\n')
            else:
                fw.writelines(line)
        fw.close()
        
    # def conj_ou(self, ref_case, ref_invars_str, nla_ou):
    def conj_ou(self, ref_case, ref_invars, nla_ou):
        """Update ou mapping for conjunction refinement.
        This will also update refine.inv file for static run. 
        """
        # gen_invars_str = ' && '.join(ref_invars_str)
        # ref_conj_str = f'!({gen_invars_str})'
        # ref_conj = DynSolver.parse(ref_conj_str)
        ref_conj = and_list(ref_invars)
        [ref_loc] = re.findall(r'\d+', ref_case) 
        (nla, if_ou, else_ou) = nla_ou[ref_loc]
        if 'if' in ref_case:
            vtrace_if = f'vtrace_if_{ref_loc}'
            vtrace_else = f'vtrace_else_{ref_loc}'
            if not (DynSolver.is_member(if_ou, Not(ref_conj))):
                if_ou.append(Not(ref_conj))
            if not (DynSolver.is_member(else_ou, ref_conj)) :
                else_ou = [Or(And(else_ou), ref_conj)]
                # else_ou.append(Or(ref_conj))
            # if_ou, else_ou = DynSolver().remove_identical(if_ou, else_ou)
            nla_ou[ref_loc] = (nla, if_ou, else_ou)
            if_ou_str = list(map(lambda inv: Z3.to_string(inv),if_ou))
            else_ou_str = list(map(lambda inv: Z3.to_string(inv),else_ou))
            self.replace_invarsf(vtrace_if, if_ou_str)
            self.replace_invarsf(vtrace_else, else_ou_str)
            if settings.init_ou:
                vtrace_else = f'vtrace_else_{ref_loc}'
                else_ou.append(ref_conj)
                else_ou = [Or(else_ou)]
                nla_ou[ref_loc] = (nla, if_ou, else_ou)
                mlog.debug(f'else_ou after merge from if:\n  {else_ou} ')
                else_ou_str = list(map(lambda inv: Z3.to_string(inv),else_ou))
                mlog.debug(f'else_ou_str after merge from if:\n  {else_ou_str} ')
                self.replace_invarsf(vtrace_else, else_ou_str)
                 
        elif 'else' in ref_case:
            if not (DynSolver.is_member(else_ou, Not(ref_conj))):
                else_ou.append(Not(ref_conj))
            if not (DynSolver.is_member(if_ou, ref_conj)):
                if_ou = [Or(and_list(if_ou), ref_conj)]
                # if_ou.append(Or(ref_conj))
            vtrace_else = f'vtrace_else_{ref_loc}'
            vtrace_if = f'vtrace_if_{ref_loc}'
            # if_ou, else_ou = DynSolver().remove_identical(if_ou, else_ou)
            nla_ou[ref_loc] = (nla, if_ou, else_ou)
            else_ou_str = list(map(lambda inv: Z3.to_string(inv),else_ou))
            if_ou_str = list(map(lambda inv: Z3.to_string(inv),if_ou))
            self.replace_invarsf(vtrace_else, else_ou_str)
            self.replace_invarsf(vtrace_if, if_ou_str)

        
    def disj_ou(self, ref_case, ref_invars, nla_ou):
        """Update ou mapping for disjunction refinement.
         This will also update refine.inv file for static run. 
        """

        # ref_invars = list(map(lambda inv: DynSolver.parse(inv), ref_invars_str))
        [ref_loc] = re.findall(r'\d+', ref_case)
        (nla, if_ou, else_ou) = nla_ou[ref_loc]

        ref_conj = and_list(ref_invars)
            
        if 'if' in ref_case:
            # select_or_z3 = DynSolver.select_or(if_ou, ref_invars)
            # mlog.debug(f'final refined formula :\n {select_or_z3}')
            # if_ou = select_or_z3
            # if_ou, else_ou = DynSolver().remove_identical(if_ou, else_ou)
            
            if_ou_convex = DS.get_convex(Or(And(if_ou), And(ref_invars)))
            if if_ou_convex:
                if_ou = if_ou_convex
            else:
                if_ou=[Or(and_list(if_ou), ref_conj)]
            nla_ou[ref_loc] = (nla, if_ou, else_ou)

            vtrace_name = f'vtrace_if_{ref_loc}'
            if_ou_str = list(map(lambda inv: Z3.to_string(inv),if_ou))
            self.replace_invarsf(vtrace_name, if_ou_str)

        elif 'else' in ref_case:
            # select_or_z3 = DynSolver.select_or(else_ou, ref_invars)
            # mlog.debug(f'final refined formula :\n {select_or_z3}')
            # else_ou = select_or_z3
            # if_ou, else_ou = DynSolver().remove_identical(if_ou, else_ou)

            else_ou_convex = DS.get_convex(Or(And(else_ou), And(ref_invars)))
            if else_ou_convex:
                else_ou = else_ou_convex
            else:
                else_ou = [Or(and_list(else_ou), ref_conj)]

            nla_ou[ref_loc] = (nla, if_ou, else_ou)

            vtrace_name = f'vtrace_else_{ref_loc}'
            else_ou_str = list(map(lambda inv: Z3.to_string(inv), else_ou))
            self.replace_invarsf(vtrace_name, else_ou_str)
    
    
    def add_vtrace(self, from_file, to_file):
        '''add trace from_file to to_file
        '''
        vtrace_fr = open(from_file, 'r')
        gen_fw = open(to_file, 'a')
        vtrace_list = vtrace_fr.readlines()
        # vtrace = CM.vtrace_case(error_case)
        for line in vtrace_list[1:]:
            gen_fw.write(line)
        vtrace_fr.close()
        gen_fw.close()
     

    def join_vtrace(self, vtrace_f1, vtrace_f2, des_f):
        '''merge vtrace1 and vtrace2 into vtrace_join
        '''
        shutil.copy(vtrace_f1, des_f)
        fr2 = open(vtrace_f2, 'r')
        vtraces2 = fr2.readlines()
        fw_join = open(des_f, 'a')
        for line in vtraces2[1:]:
            fw_join.write(line)
        fr2.close()
        fw_join.close()
 
