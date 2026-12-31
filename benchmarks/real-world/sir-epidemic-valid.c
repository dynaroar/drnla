/*
 * Integer-only SIR epidemic abstraction with one nonlinear loop guard.
 *
 * Real-world/source-program citation:
 *
 *   Source program family:
 *     EpiRecipes, "Program 2.1 (SIR model) - original C code"
 *     https://epirecipes.github.io/epicookbook/chapters/kr08/2_1/c_original
 *
 *   EpiRecipes states that this is the C version of Program 2.1 from
 *   Keeling and Rohani, "Modeling Infectious Disease in Humans and Animals".
 *
 *   Book citation:
 *     Matt J. Keeling and Pejman Rohani,
 *     Modeling Infectious Diseases in Humans and Animals,
 *     Princeton University Press, 2008.
 *     https://books.google.com/books/about/Modeling_Infectious_Diseases_in_Humans_a.html?id=G8enmS23c6YC
 *
 * Real-world meaning of variables:
 *
 *   S:
 *     Number of susceptible people.
 *     These are people who can still become infected.
 *
 *   I:
 *     Number of currently infectious people.
 *     These people can transmit infection to susceptible people.
 *
 *   R:
 *     Number of recovered/removed people.
 *     These people are no longer infectious in this simple closed SIR model.
 *
 *   N:
 *     Total population size.
 *     The model maintains S + I + R = N.
 *
 *   day:
 *     Discrete simulation day.
 *
 *   MAX_DAYS:
 *     Finite time horizon for the simulation.
 *
 *   active:
 *     Verification/control variable.
 *     active = 1 means the epidemic simulation loop is still running.
 *     active = 0 means the loop has exited.
 *
 *   mitigation:
 *     Verification/control variable.
 *     mitigation = 1 means an intervention is active.
 *     mitigation = 0 means no intervention is active.
 *
 * Nonlinear arithmetic location:
 *
 *   The only nonlinear arithmetic expression in this program is in the
 *   while-loop guard:
 *
 *       S * I > 0
 *
 *   This has the real-world meaning:
 *
 *       Continue the epidemic simulation while there is at least one
 *       susceptible person and at least one infectious person.
 *
 * Exact linear replacement:
 *
 *   Because S and I are integer population counts, the program invariant is:
 *
 *       S >= 0 && I >= 0
 *
 *   Therefore, over this program context:
 *
 *       S * I > 0
 *
 *   is exactly equivalent to:
 *
 *       S > 0 && I > 0
 *
 *   So the loop guard:
 *
 *       while (day < 365 && S * I > 0)
 *
 *   can be replaced exactly by:
 *
 *       while (day < 365 && S > 0 && I > 0)
 *
 * CTL property of interest:
 *
 *   AG(active = 1 && I >= 50 -> AF(mitigation = 1 || active = 0))
 *
 * Meaning:
 *
 *   On all executions, whenever the epidemic simulation is active and the
 *   number of infectious people reaches at least 50, the system must eventually
 *   either enable mitigation or exit the epidemic loop.
 *
 * Why the nonlinear guard matters:
 *
 *   The truth of the CTL property depends on whether the loop continues to a
 *   future state where mitigation can be enabled. The nonlinear guard S * I > 0
 *   controls exactly that continuation condition. Replacing it with the exact
 *   linear conjunction S > 0 && I > 0 preserves the transition behavior under
 *   the integer population-count invariant.
 */

int main(void) {
    int S = 999;
    int I = 1;
    int R = 0;
    int day = 0;

    int active = 1;
    int mitigation = 0;

    /*
     * Original nonlinear loop guard:
     *
     *   day < 365 && S * I > 0
     *
     * Exact linear replacement:
     *
     *   day < 365 && S > 0 && I > 0
     */
    while (day < 365 && S * I > 0) {
        active = 1;

        /*
         * Intervention policy:
         *
         * If at least 50 people are infectious, enable mitigation.
         * This threshold is abstracted for verification; it is not copied
         * verbatim from the source program.
         */
        if (I >= 50) {
            mitigation = 1;
        } else {
            mitigation = 0;
        }

        if (mitigation == 0) {
            /*
             * No mitigation:
             * infection can spread, but all updates are integer-linear.
             */
            if (S >= 2) {
                S = S - 2;
                I = I + 2;
            } else if (S == 1) {
                S = S - 1;
                I = I + 1;
            }

            /*
             * Recovery.
             */
            if (I > 0) {
                I = I - 1;
                R = R + 1;
            }
        } else {
            /*
             * Mitigation:
             * no new infections, faster recovery.
             * All updates are integer-linear.
             */
            if (I >= 3) {
                I = I - 3;
                R = R + 3;
            } else {
                R = R + I;
                I = 0;
            }
        }

        day = day + 1;
    }

    active = 0;

    return 0;
}

/*
 * Linearized version of the only nonlinear location:
 *
 * Replace:
 *
 *   while (day < 365 && S * I > 0)
 *
 * with:
 *
 *   while (day < 365 && S > 0 && I > 0)
 *
 * under the invariant:
 *
 *   S >= 0 && I >= 0
 */

/*
 * Main CTL property:
 *
 *   AG(active = 1 && I >= 50 -> AF(mitigation = 1 || active = 0))
 *
 * Supporting linear invariants/properties:
 *
 *   AG(S >= 0 && I >= 0 && R >= 0)
 *
 *   AG(S + I + R = N)
 *
 *   AG(active = 0 -> I = 0 || S = 0 || day >= MAX_DAYS)
 *
 *   AG(mitigation = 1 -> I >= 50 || active = 0)
 */
