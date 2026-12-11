# Improved Upper Bound $|\mathcal{F}| \le \frac{310}{997} \cdot 2^n$ on Sum-Intersecting Families (`arXiv:2304.14167`)

Standalone `Init`-only Lean 4.36.0 formalization (`0` Mathlib, `0` `sorry`, `0` `axiom`, `0` `native_decide`) proving an explicit strict improvement over the published world record of Berger and Mani (*European J. Combin.* **120** (2024), 103963, `arXiv:2304.14167`, Theorem 1.3):

> **Theorem (`sum_intersecting_bound` & `sum_intersecting_strictly_beats_berger_mani`).**
> For every $n \in \mathbb{N}$ and every sum-intersecting family $\mathcal{F} \subseteq 2^{\{1, \dots, n\}}$ (meaning that for all $A, B \in \mathcal{F}$, there exist $x, y, z \in A \cap B$, not necessarily distinct, with $x + y = z$),
> $$997 \cdot |\mathcal{F}| \le 310 \cdot 2^n \qquad \Longleftrightarrow \qquad |\mathcal{F}| \le \frac{310}{997} \cdot 2^n \approx 0.3109328 \cdot 2^n.$$
> In particular, since $\frac{310}{997} < \frac{8}{25} = 0.32$ ($7750 < 7976$), every nonempty sum-intersecting family satisfies $25 \cdot |\mathcal{F}| < 8 \cdot 2^n$.

## Proof Overview (100% Finite, Elementary, Pure-`Nat`/`Int`)

Full mathematical details are in [PROOF_BLUEPRINT.md](PROOF_BLUEPRINT.md). Key ingredients formalized from scratch in [SumIntersectingBounds.lean](SumIntersectingBounds.lean):

1. **Exact Finite-Torus Discretization (`Q = 3 * n!`):** Replaces the continuous random Bohr sum-free set $S^\alpha = \{x \in [n] : \{\alpha x\} \in [1/3, 2/3)\}$ with the exact finite uniform family $T_r = \{x \in [n] : \lfloor r / d_x \rfloor \bmod 3 = 1\}$ ($d_x = Q / (3x)$, $0 \le r < Q$), proving exact sum-freeness (`torusSet_isSumFree`) and exact marginals $\sum_{r < Q} |S \cap T_r| = |S| Q / 3$ (`three_mul_sum_interCard`) with zero measure theory.
2. **Exact Discrete Bohr Cell-Cover Bounds:** Proves the half-Bohr involution $r \mapsto Q - 1 - r$ and discrete translation injection (`two_mul_cell_le_N0`), yielding $2 N_k \le N_0$ (`two_mul_Nk_le_N0`), $N_{k-1} \le k N_0$ (`Nk_sub_one_le_k_mul_N0`), and $N_1 \le 16 N_0$ for $|S| = 4$ (`N1_le_16_mul_N0_of_card_four`).
3. **Elementary Bijection Proof of Shakan's Pairwise Formula:** Proves $9 a b \cdot N_{xy} = Q \cdot (a b + 2 \chi_3(a b))$ (`nine_mul_pairCount_eq`) directly on $\mathbb{Z}/Q\mathbb{Z}$ with zero Dedekind sums.
4. **Universal Integer Dual Weight Bound (`weightM_ge_neg_310_Q`):** Proves $M(S) = (-1)^{|S|}(687 N_0(S) - 444 N_1(S)) \ge -310 Q$ for every $S \subseteq [n]$ across all 7 cases ($k = 0, 1, 2, 3, 4$, all even $k \ge 6$, and all odd $k \ge 5$ via 5-subset triple averaging + ratio-4/ratio-7 multiplier chains).
5. **Finite Walsh–Hadamard Parseval & Involution Support Vanishing:** Proves exact integer Parseval (`walsh_parseval`), coordinate-flip involution vanishing (`sum_chiW_weightAtT_eq_zero`), $\sum_S \hat{f}(S)^2 M(S) = 0$ (`sum_fhat_sq_weightM_eq_zero`), and the flagship inequalities `sum_intersecting_bound` and `sum_intersecting_strictly_beats_berger_mani`.

## Exported Theorems & Axiom Hygiene

| Theorem | Statement Summary | Axioms |
| :--- | :--- | :--- |
| `torusSet_isSumFree` | Every discrete torus set $T_r$ is sum-free | `[propext, Classical.choice, Quot.sound]` |
| `three_mul_sum_interCard` | $3 \sum_{r<Q} |S \cap T_r| = |S| \cdot Q$ | `[propext, Classical.choice, Quot.sound]` |
| `two_mul_Nk_le_N0`, `Nk_sub_one_le_k_mul_N0`, `N1_le_16_mul_N0_of_card_four` | Discrete Bohr cell-cover inequalities | `[propext, Classical.choice, Quot.sound]` |
| `nine_mul_pairCount_eq` | Exact discrete Shakan pairwise identity | `[propext, Classical.choice, Quot.sound]` |
| `weightM_ge_neg_310_Q` | $M(S) \ge -310 Q$ for all $S \subseteq [n]$ | `[propext, Classical.choice, Quot.sound]` |
| `walsh_parseval` | $\sum_S \hat{f}(S)^2 = 2^n |\mathcal{F}|$ | `[propext, Quot.sound]` |
| `sum_fhat_sq_weightM_eq_zero` | $\sum_S \hat{f}(S)^2 M(S) = 0$ for sum-intersecting $\mathcal{F}$ | `[propext, Classical.choice, Quot.sound]` |
| `sum_intersecting_bound` | $997 \cdot |\mathcal{F}| \le 310 \cdot 2^n$ for all $n, \mathcal{F}$ | `[propext, Classical.choice, Quot.sound]` |
| `sum_intersecting_strictly_beats_berger_mani` | $997 |\mathcal{F}| \le 310 \cdot 2^n \land 25 \cdot 310 < 8 \cdot 997 \land (|\mathcal{F}| > 0 \to 25 |\mathcal{F}| < 8 \cdot 2^n)$ | `[propext, Classical.choice, Quot.sound]` |

## Verification

```bash
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean -DwarningAsError=true SumIntersectingBounds.lean
python3 verify.py
```

Both commands exit with code `0` (`~9.2s` Lean compile, `0` warnings, `5/5` Python verifier checks).

## License

MIT License — see [LICENSE](LICENSE).


---

## Companion Theorem: Exact `480/997` Level-1 Fourier Decoupling Threshold & Sharp $c = 3/4$ Algebraic Inequality

Self-contained verification in [`verify_wave_companion.py`](verify_wave_companion.py) (`verify_wave_companion_receipt.json`) and Section 7 of [`paper/main.tex`](paper/main.tex):

1. **Exact Cell-LP Saddle & `480/997` Decoupling Threshold:** Colliding the $k = 4$ cell-LP vertex $p = (10, 160, 0, 32, 5)/207$ with $m_1(r) = -\frac{2}{3} + \frac{r}{3}$ pins the exact saddle $r^* = 148/229$, $m^* = -310/687$, proving that within the 1-parameter $(N_0, N_1)$ family over the $k=4$ cell-LP polytope $\mathcal{P}_4$, any continuous universal upper bound on normalized Level-1 Fourier weight $W_1(\mathcal{F}) := \frac{1}{\mu}\sum_{|S|=1}\hat{f}(S)^2$ (with $\hat{f}$ normalized so $\sum_S \hat{f}(S)^2 = \mu$) yields a strict improvement over $|\mathcal{F}| \le \frac{310}{997} 2^n$ if and only if $W_1(\mathcal{F}) < \frac{480}{997}$ at $\mu = \frac{310}{997}$.
2. **Sharp $c = 3/4$ One-State Bellman Level-1 Fourier Inequality:** For every $n \ge 0$ and every Boolean function $f: \{0,1\}^n \to \{0,1\}$ of density $\mu = \mathbb{E}[f]$, 1-state Minkowski Bellman induction (proved elementarily in `paper/main.tex` Proposition 7.1 and certified globally in Z3 `QF_NRA` as `unsat` at $c = 3/4$, `sat` counterexample at $c = 0.76$) proves the algebraic inequality
   $$\sum_{|S|=1} \hat f(S)^2 \;\le\; \mu(1 - \mu)\!\left(1 - \frac{3}{4}(1 - 2\mu)^2\right).$$
   Here $c = 3/4$ is sharp **strictly for the 1-state Minkowski Bellman super-solution ansatz** $\psi_{2,c}(\mu) = \mu(1-\mu)(1 - c(1-2\mu)^2)$ (not across all Boolean functions). At $\mu = 310/997$, the normalized bound `0.61517` strictly beats both Parseval (`0.68907`) and Chang (`0.72645`), while remaining above `480/997` (`0.48144`), explaining why 1-state Bellman induction alone cannot cross the `480/997` threshold.
3. **Prior-Art Separation & Boolean Noise-Stability Context:**
   - **Separation from Lei Yu (2025, `arXiv:2504.02593`, *On Average Distance, Level-1 Fourier Weight, and Chang's Lemma*):** Yu (2025) studies the true asymptotic/global level-1 Fourier extremum on $\{0,1\}^n$ (equivalently minimum average distance), proving via eventual Gaussian stop-loss domination that Hamming balls asymptotically maximize level-1 weight for small densities $\mu < a_0$ as $n \to \infty$ and strengthening Chang's lemma across small- and large-density regimes. By contrast, our Proposition 7.1 is an explicit, dimension-free closed-form quartic bound valid for all $n \ge 0$ and all $\mu \in [0,1]$, where $c = 3/4$ is sharp solely within the 1-state Bellman ansatz $\psi_{2,c}$ and serves specifically as a barrier diagnostic for the `480/997` sum-intersecting cell-LP saddle.
   - **Boolean Noise-Stability Context (Javanmard–Mirrokni–Woodruff 2026, `arXiv:2612.11578`, *A Proof of the Symmetric $q$-Stability Conjecture for Boolean Functions on $[1/2, 9]$*):** Javanmard, Mirrokni, and Woodruff establish Lean 4-verified symmetric $q$-stability bounds $\mathbb{E}[(T_\rho g)^q + (1 - T_\rho g)^q]$ for balanced Boolean functions ($\mathbb{E}[g] = 1/2$) under the Bonami–Beckner noise operator $T_\rho$ across $q \in [1/2, 9]$ and $\rho \in [-1, 1]$, providing complementary hypercontractive noise-stability context at $\mu = 1/2$ distinct from our unbalanced level-1 Fourier barrier on sum-intersecting discrete cube families.

```bash
python3 verify_wave_companion.py
```
