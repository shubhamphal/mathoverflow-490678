# The Hochschild Cohomology Algebra and Nilpotence Dichotomy of Arbitrary Field Extensions (MathOverflow 490678)

Lean 4 formalization and companion AMS LaTeX paper resolving [MathOverflow question 490678](https://mathoverflow.net/questions/490678) (*What is the Hochschild cohomology algebra of a function field of infinite transcendence degree?*, posed by Fernando Muro on April 7, 2025).

## Main Results

Working directly from the categorical Yoneda `Ext` graded `F`-algebra `HH k F` (`Ext^n_{F tensor_k F}(F, F)`) across arbitrary universe levels, characteristics, transcendence degrees, and cardinalities without separability or finite-generation hypotheses, `Mathoverflow490678.lean` establishes:

- **All-characteristic HKR, infinite function fields, and non-generation** (`yonedaAlgebraEquivBarCohomology`, `hochschildCohomology_hkr_algebra`, `hochschildCohomology_genRatFunc`, `hochschildCohomology_infRatFunc`, `exteriorDerToHH_injective_and_generation`, `infRatFunc_not_finitely_deg_generated`): for every Mac Lane separable extension `k <= F`, `HH^*_k(F, F)` is isomorphic as a graded `F`-algebra to the denominator-free shuffle-wedge algebra `AltAlgebra F (Omega^1_{F/k})`, and for any generalized rational function field `GenRatFunc k I = Frac(k[x_i : i in I])` over any field `k` (including imperfect `k`) to `CompletedExteriorSeries F I`. The canonical map from `ExteriorAlgebra F (Derivation k F F)` is always injective, and `HH^*_k(F, F)` is generated in bounded degree if and only if `Omega^1_{F/k}` is finite-dimensional.
- **Sharp characteristic nilpotence dichotomy** (`separable_charP_pow_prime_zero`, `separable_charTwo_sq_zero`, `infRatFuncSymplectic_properties`, `infRatFunc_nonNilpotent_iff`, `nonNilpotent_iff_general`, `augmentationIdeal_nilpotent_iff`, `augmentationIdeal_bounded_nilpotence_iff`): for `InfRatFunc k = k(x_0, x_1, ...)`, a non-nilpotent element `x` with `x 0 = 0` exists if and only if `ringChar k = 0` (witnessed by the infinite symplectic `2`-class `omega` satisfying `omega^m = m! omega^{[m]}`, whereas in prime characteristic `p` every `x` with `x 0 = 0` satisfies `x^p = 0` with sharp exponent `omega^(p - 1) != 0` while the augmentation ideal itself remains non-nilpotent), refuting unrestricted positive-degree non-nilpotence in positive characteristic and classifying nilpotence across all field extensions.
- **Inseparable extensions in all prime characteristics** (`exists_adaptedPBasis`, `hochschildHomology_general_charP`, `wittEmbed_injective_and_not_isNilpotent`, `degreeOne_hasseSchmidt_dichotomy_odd`, `degreeOne_hasseSchmidt_dichotomy_charTwo`, `charTwo_height_contrast`, `hochschildCohomology_general_oddCharP`, `hochschildCohomology_general_charTwo`): given an adapted `p`-basis `(J, I_1)` of an arbitrary field extension `k <= F` in prime characteristic `p`, `HH^*_k(F, F)` is isomorphic as a graded `F`-algebra to `CompletedExtPolySeries F J I_1` for every odd prime `p`, and to the completed Clifford-polynomial algebra `CliffordExtPolySeries F J I_1 C` (with `e_j^2 = sum_i C_{i, j} T_i` governed by the row-finite Frobenius-Cartier matrix `C`) for `p = 2`.

## Repository Layout

- `Mathoverflow490678.lean` -- complete self-contained Lean 4 formalization (zero `sorry`, zero custom axioms).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement/solution separation and configuration for independent kernel and comparator verification (axioms restricted to `propext`, `Quot.sound`, and `Classical.choice`).
- `paper/mathoverflow_490678.tex`, `paper/mathoverflow_490678.pdf` -- companion 47-page AMS LaTeX paper.
- `formalization.yaml` -- structured metadata for the [Palomar formalization registry](https://submit.palomar-registry.org/).

## Verification

With Lean `v4.35.0-rc2` (see `lean-toolchain`) and `lake`:

```sh
lake exe cache get
lake build
./scripts/check-lean-sources.py Challenge.lean Solution.lean Mathoverflow490678.lean
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache License 2.0 (see `LICENSE`).
