# Fixed-coordinate ribbon verification, November 28, 2026

For the uniform symmetric channel on $m\ge3$ symbols, with crossover
probability $0\le\alpha\le1$ and real $1<p\le q$, fix any symbol $i$.
Membership in the catalogue's KL ribbon is equivalent to norm contraction
on all nonnegative inputs constant away from $i$. Equivalently, set
$M=m-1$ and $\lambda=1-\alpha-\alpha/M$. The scalar inequality

$$
\frac{(1+\lambda t)^q+M(1-\lambda t/M)^q}{m}
\le
\left(\frac{(1+t)^p+M(1-t/M)^p}{m}\right)^{q/p}
$$

must hold for every $t\in[-1,M]$. These are threshold-one statements.
They test membership in the ribbon for each prescribed exponent pair.

The two formal equivalences are
`InfoTheory.Solutions.HypercontractivityRibbonDiscrete.ribbon_iff_oneCoordinate`
and `InfoTheory.Solutions.HypercontractivityRibbonDiscrete.ribbon_iff_scalar`.
Both are defined in
[HypercontractivityRibbonDiscreteOneCoordinate.lean](lean/InfoTheory/Solutions/HypercontractivityRibbonDiscreteOneCoordinate.lean).
The catalogue entry point derives the frozen implication from the
fixed-coordinate equivalence.

## Reproduction

Use a disposable checkout of the [source catalogue](https://github.com/gokhanmergen/information-theory-problems/tree/792d2bc2cefbf0869eeb337830d83f31b1fa915b)
at revision `792d2bc2cefbf0869eeb337830d83f31b1fa915b`, and copy the contents of
this folder's `lean/InfoTheory/Solutions/` into its `lean/InfoTheory/Solutions/`.
This selects the included catalogue entry point for the build. The checked run used
Lean `v4.36.0` and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Run the following commands from the catalogue root with those dependencies installed.

```sh
python3 scripts/verify_proof.py --check-lock
python3 scripts/verify_proof.py --verify hypercontractivity-ribbon-discrete
cd lean
lake env leanchecker InfoTheory.Solutions.HypercontractivityRibbonDiscreteOneCoordinate
lake env lean --stdin <<'LEAN'
import InfoTheory.Solutions.HypercontractivityRibbonDiscreteOneCoordinate
#print axioms InfoTheory.Solutions.HypercontractivityRibbonDiscrete.ribbon_iff_oneCoordinate
#print axioms InfoTheory.Solutions.HypercontractivityRibbonDiscrete.ribbon_iff_scalar
LEAN
```

## Results

```text
STATEMENT LOCK CHECK PASSED: 130 frozen files match SHA-256 hashes.
VERIFIED hypercontractivity-ribbon-discrete: OK proof of InfoTheory.Problems.HypercontractivityRibbonDiscrete.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
```

The additional module passed separate kernel replay. The axiom reports for both
stronger equivalences contain only `propext`, `Classical.choice`, and `Quot.sound`.
The frozen problem module had SHA-256
`c09c4a491e55b0e6aea6ebc5ece9a0b3664cdfdf994ef6c849305bd77b5d5704`.
The [original receipt](VERIFICATION.txt) records the November 27 result.
