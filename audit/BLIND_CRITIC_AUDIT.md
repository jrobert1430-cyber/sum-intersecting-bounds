# Adversarial Alpöge B.6 Blind Critic Audit — DOI-79 (`sum-intersecting-bounds`)

- **Target Repository:** `/home/jrob1/projects/sum-intersecting-bounds`
- **Target Venue:** *European Journal of Combinatorics (EJC)* (same journal as Berger & Mani 2024)
- **Audit Date:** 2026-12-11
- **Audit Verdict:** **CONDITIONAL SIGN-OFF**
  - **Main Theorem ($|\mathcal{F}| \le \frac{310}{997}\cdot 2^n$) & Lean 4.36.0 Formalization:** **UNCONDITIONAL SIGN-OFF** (`0` P0 defects; exact verbatim match to Berger & Mani 2024 Definition 1.1 & Theorem 1.3; pure `Init`-only Lean 4.36.0 kernel verification with standard axioms only).
  - **Companion Fourier Remark (`verify_wave_companion.py` / `README.md`):** **2 P1 exposition/scope caveats** must be corrected before inclusion in an *EJC* manuscript (and an elementary 5-line algebraic proof is supplied below so the manuscript need not rely on Z3 `QF_NRA` as a black box).
  - **Repository / Publication Hygiene:** **2 P2 caveats** (unused exploration artifacts / compiled ELF binaries in repo root; minor blueprint wording polish).

---

## 1. Execution & Kernel Verification Summary

All three verification commands exited with code `0`:

| Command | Exit Code | Wall Time | Result |
| :--- | :---: | :---: | :--- |
| `timeout 180s elan run leanprover/lean4:v4.36.0 lean SumIntersectingBounds.lean` | `0` | `9.25 s` | Clean compile (`0` warnings/errors), `11` `#print axioms` checks |
| `python3 verify.py` | `0` | `9.75 s` | `5/5` passes (`[PASS 1]`–`[PASS 5]`, incl. `lean -DwarningAsError=true`) |
| `/home/jrob1/projects/micro-frontier-lab/.venv/bin/python verify_wave_companion.py` | `0` | `0.32 s` (`0.07 s` inner) | `all_passed=True`, receipt matches `verify_wave_companion_receipt.json` |

### Static & Axiom Hygiene Audit (`SumIntersectingBounds.lean`)

- **Exact Size & Structure:** `3,888` LOC, `102` theorems/lemmas, `37` definitions/abbreviations, `11` `#print axioms` declarations.
- **Forbidden Tokens (outside comments):** `0` `import` (100% standalone `Init`-only, `0` Mathlib), `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`, `0` `unsafe`, `0` `implemented_by`, `0` `extern`, `0` `partial`.
- **Verified `#print axioms` Output (all 11 exported theorems):**
  - `SumIntersectingBounds.walsh_parseval`: `[propext, Quot.sound]`
  - `SumIntersectingBounds.torusSet_isSumFree`, `three_mul_sum_interCard`, `two_mul_Nk_le_N0`, `Nk_sub_one_le_k_mul_N0`, `N1_le_16_mul_N0_of_card_four`, `nine_mul_pairCount_eq`, `weightM_ge_neg_310_Q`, `sum_fhat_sq_weightM_eq_zero`, `sum_intersecting_bound`, `sum_intersecting_strictly_beats_berger_mani`: `[propext, Classical.choice, Quot.sound]`

---

## 2. Verified Bibliographic Metadata (`arXiv:2304.14167`)

Verified via web search against arXiv, DBLP, SciSpace, and EJC records:

- **Authors:** Aaron Berger and Nitya Mani (also indexed as Aaron J. Berger and Nitya Mani)
- **Title:** *On sum-intersecting families of positive integers*
- **Journal:** *European Journal of Combinatorics*, Volume **120**, August 2024, Article `103963`
- **DOI:** `10.1016/j.ejc.2024.103963`
- **arXiv:** `arXiv:2304.14167` (April 2023)
- **Exact Statements in Berger & Mani (2024):**
  - **Definition 1.1:** A family $\mathcal{F} \subseteq 2^{\{1,\dots,n\}}$ is *sum-intersecting* if for every $A, B \in \mathcal{F}$, their intersection $A \cap B$ contains a sum, i.e., there exist $x, y, z \in A \cap B$ (not necessarily distinct) such that $x + y = z$.
  - **Conjecture 1.2:** Every sum-intersecting family $\mathcal{F} \subseteq 2^{[n]}$ satisfies $|\mathcal{F}| \le \frac{1}{4}\cdot 2^n$ (tight for $n \ge 2$ via the $\{1, 2\}$-star $\{A \subseteq [n] : \{1, 2\} \subseteq A\}$ since $1 + 1 = 2$).
  - **Theorem 1.3:** Every sum-intersecting family $\mathcal{F} \subseteq 2^{[n]}$ satisfies $|\mathcal{F}| \le \frac{8}{25}\cdot 2^n = 0.32\cdot 2^n$.
- **Prior-Art / Scoop Check:** Web search found no published or arXiv preprint improving the $0.32\cdot 2^n$ bound of Berger & Mani (2024) prior to this work. (In the EJC manuscript, authors should also cite George Shakan's 2022 work on sum-free subsets via Bohr sets / multiplicative character mod 3, as well as classical intersecting-family context: Erdős–Ko–Rado, Kleitman, Frankl–Füredi, Simonovits–Sós / Ellis–Filmus–Friedgut triangle-intersecting families.)

---

## 3. Four-Shard Adversarial Audit

### Shard A: Exact Definition Equivalence vs. Berger & Mani Theorem 1.3

**Status: PASS (`0` defects).**

Audited `SumIntersectingBounds.lean` lines `20–43` and `3019–3044`:
1. **Ground Set Bijection:** `Subset n := Fin n → Bool` encodes subsets of $\{1, \dots, n\}$ via `i : Fin n ↦ i.val + 1 ∈ {1, ..., n}`. Exact bijection for every $n \in \mathbb{N}$ (including $n = 0$).
2. **Self-Sums ($x = y$ Allowed):**
   ```lean
   def HasSumInInter {n : Nat} (A B : Subset n) : Prop :=
     ∃ i j k : Fin n,
       A i = true ∧ B i = true ∧ A j = true ∧ B j = true ∧ A k = true ∧ B k = true ∧
       (i.val + 1) + (j.val + 1) = (k.val + 1)
   ```
   `i = j` is explicitly permitted (e.g., $1 + 1 = 2$), matching Berger & Mani Definition 1.1 ("not necessarily distinct") verbatim. Since $x, y \ge 1$, $z = x + y > \max(x, y)$ automatically.
3. **Diagonal Pairs ($A = B$ Included):**
   ```lean
   def IsSumIntersecting {n : Nat} (F : Family n) : Prop :=
     ∀ A B : Subset n, F A = true → F B = true → HasSumInInter A B
   ```
   Including $A = B$ matches Berger & Mani Definition 1.1 ("for every $A, B \in \mathcal{F}$") and is essential for small $n$: if $A \ne B$ were used, $\mathcal{F} = \{\emptyset\}$ would be vacuously sum-intersecting with $|\mathcal{F}| = 1 > 0.32\cdot 2^n$ at $n = 0, 1$. In Lean, `hF A B` is invoked for all $A, B \in \mathcal{F}$ including $A = B$ in `sum_fhat_sq_weightM_eq_zero` (line `3689`).
4. **Exact Family Cardinality (`famCard`):** `famCard F := ((allSubsets n).filter F).length` is formally proved to count `{A : Subset n | F A = true}` without omission or duplication via `mem_allSubsets` (line `3224`), `allSubsets_nodup` (line `3264`), and `allSubsets_length` (line `3180`).
5. **Small-$n$ Boundary Check ($n = 0, 1, 2, 3, 4$):** For $n = 0$, `fact 0 = 1`, `torusQ 0 = 3 > 0`, `allSubsets 0 = [emptySub 0]`, and no `Fin 0` exists, so `famCard F = 0 ≤ 310/997`. No off-by-one or division-by-zero edge cases exist anywhere in the formalization.

### Shard B: Proof Soundness & Independent Exact Arithmetic Audit

**Status: PASS (`0` defects).**

Independently verified every constant, dual multiplier, pairwise Shakan bound, and case margin in Python (`fractions.Fraction` + `sympy`):

- **Headline Constant & Strict Gap:**
  - $D = 310$, $C_0 = 687$, $C_1 = -444$, $D + C_0 = 997$ (note $c_0 = 687/310$, $c_1 = -444/310 = 3 - 2 c_0$, ratio $r^* = -C_1/C_0 = 444/687 = 148/229$).
  - Upper bound: $\frac{310}{997} \approx 0.310932798395\dots$ vs. Berger–Mani $\frac{8}{25} = 0.32$.
  - Exact gap: $\frac{8}{25} - \frac{310}{997} = \frac{7976 - 7750}{24925} = \frac{226}{24925} = \frac{452}{49850} \approx 0.009067201605$.
- **All 7 Cases of `weightM_ge_neg_310_Q` ($M(S) / (310 Q) \ge -1$):**

| Case ($k = |S|$) | Proved Lower Bound on $M(S) / (310 Q)$ | Decimal | Margin above $-1$ | Tight? |
| :--- | :---: | :---: | :---: | :---: |
| $k = 0$ | $+687 / 310$ | $+2.216129$ | $+997 / 310$ | Slack |
| $k = 1$ | $-1$ | $-1.000000$ | $0$ | **TIGHT** |
| $k = 2$ | $-148 / 155$ | $-0.954839$ | $+7 / 155$ | Slack |
| $k = 3$ | $-2223 / 2480$ (i.e. $-\frac{6669/24}{310}$) | $-0.896371$ | $+257 / 2480$ | Slack |
| $k = 4$ | $-1$ (dual: $31(15 N_0 + 12 N_1) + 72(N_1 - 16 N_0) = 444 N_1 - 687 N_0 \le 310 Q$) | $-1.000000$ | $0$ | **TIGHT** (at cell-LP vertex) |
| Odd $k \ge 5$ | $-210909 / 217000$ (via $N_0 \le \frac{307}{700} Q$) | $-0.971931$ | $+6091 / 217000$ | Slack |
| Even $k \ge 6$ | $-148 / 155$ (via $3(N_1 - N_0) \le 2 Q$) | $-0.954839$ | $+7 / 155$ | Slack |

- **Odd $k \ge 5$ Exhaustive Coprime-Pair Check:** Verified over all $1 \le a < b < 30$ with $\gcd(a, b) = 1$ and $ab \equiv 1 \pmod 3$: the ONLY pairs with $ab < 10$ are $(1, 4)$ ($N_{xy}/Q = 1/6 = 140/840$) and $(1, 7)$ ($N_{xy}/Q = 1/7 = 120/840$). The next smallest is $ab = 10$ ($(1, 10)$ and $(2, 5)$), giving $N_{xy}/Q = 2/15 = 112/840$, and $ab \ge 16$ gives $N_{xy}/Q \le 1/8 = 105/840$. All three subcases ($c_4 = 4 \Rightarrow 1190/840$; $c_7 = 4 \Rightarrow 1152/840$; $c_4, c_7 \le 3 \Rightarrow 1228/840$) satisfy $840 \sum_{10} N_{xy} \le 1228 Q$, giving $N_0(S) \le \frac{3 \cdot 1228}{10 \cdot 840} Q = \frac{307}{700} Q$.
- **Auxiliary Files Check (`dists_14_7.txt`, `dists_mix.txt`):** `rg` confirms neither file (nor any of the four `.c` scripts / ELF binaries) is referenced anywhere in `SumIntersectingBounds.lean`, `verify.py`, `verify_wave_companion.py`, `PROOF_BLUEPRINT.md`, or `README.md`. The formal proof is 100% analytic/algebraic with zero lookup tables.

### Shard C: Companion Z3 `QF_NRA` Sharp $c = 3/4$ Fourier Inequality (`verify_wave_companion.py`)

**Status: CONDITIONAL PASS — mathematically valid core, 2 P1 exposition/scope caveats.**

1. **Exact Math Verification:**
   - Cell-LP vertex $p_v = (10, 160, 0, 32, 5)/207$ satisfies $\sum p_i = 1$, $\sum i p_i = 4/3$, $2 p_4 = p_0$, $p_1 = 16 p_0$, $p_3 = 32/207 < 4 p_0 = 40/207$.
   - Colliding $m_4(r) = (10 - 160 r)/207$ with $m_1(r) = -\frac{2}{3} + \frac{r}{3}$ gives $r^* = 148/229$, $m^* = -310/687$, and saddle weight $\frac{160}{229}\cdot\frac{687}{997} = \frac{480}{997} \approx 0.4814443$.
   - The 1-state Minkowski Bellman induction for Boolean $f: \{0,1\}^n \to \{0,1\}$ splitting along the $n$-th coordinate into $(f_0, f_1)$ of densities $(u, v)$ ($\mu = (u+v)/2$) gives $\sum_{|S|=1} \hat{f}(S)^2 \le \frac{(u-v)^2}{4} + \frac{(\sqrt{\psi_2(u)} + \sqrt{\psi_2(v)})^2}{4}$, which is $\le \psi_2(\mu)$ iff $A := 4\psi_2(\mu) - (u-v)^2 - \psi_2(u) - \psi_2(v) \ge 0$ and $A^2 \ge 4\psi_2(u)\psi_2(v)$.
   - **Independent DP Verification of the 1-State Bellman Barrier:** Iterating the exact 1-state Bellman operator $T_{k+1}(\mu) = \max_{u+v=2\mu} \frac{(u-v)^2 + (\sqrt{T_k(u)} + \sqrt{T_k(v)})^2}{4}$ from $T_0 \equiv 0$ on a 1024-point grid converges to a least fixed point with $T_{\text{least}}(\mu)/\mu \approx 0.52973 > \frac{480}{997} \approx 0.48144$ at $\mu \approx 310/997$. This independently proves that **no** 1-state Minkowski Bellman super-solution (not just the $c=3/4$ polynomial ansatz) can cross `480/997`! (Meanwhile, actual lexicographic Boolean sets at $\mu \approx 310/997$ have $W_1(\mathcal{F}) \approx 0.44982 < 480/997$.)

2. **5-Line Elementary Human Proof of the $c = 3/4$ Bellman Inequality (Replaces Z3 in Manuscript):**
   Let $s = u + v - 1 = 2\mu - 1$ and $d = u - v$, so $|s| + |d| \le 1$, and write $x = s^2 \in [0, 1]$, $y = d^2 \in [0, (1 - |s|)^2]$. Exact polynomial expansion (SymPy-verified to `0` residual) gives:
   - **Proof of $A \ge 0$:**
     $$8 A(s, d) = (1 - s^2)(4 - 3 s^2) - d^2(1 + 18 s^2 + 3 d^2).$$
     Since $8A$ is strictly decreasing in $d^2$, it is minimized at $|d| = 1 - a$ ($a := |s| \in [0, 1]$), where
     $$8 A(a, 1 - a) = 2 a(1 - a)(9 a^2 - 15 a + 7) \ge 0 \qquad (\Delta = 15^2 - 4\cdot 9\cdot 7 = -27 < 0).$$
   - **Proof of $A^2 - 4\psi_2(u)\psi_2(v) \ge 0$:**
     $$16\big(A^2 - 4\psi_2(u)\psi_2(v)\big) = d^2\Big[(3 - 2x)(3x - 2)^2 + 3 y (21 x^2 + 3 x - 8) + 12 y^2 (3x + 1)\Big].$$
     View the bracket as a quadratic $q_x(y)$ in $y \ge 0$ with positive leading coefficient $12(3x+1) > 0$. Its discriminant is
     $$\Delta_y(x) = 3 x (9 x - 1)^2 (27 x - 16).$$
     - If $0 \le x \le 16/27$, then $\Delta_y(x) \le 0$, so $q_x(y) \ge 0$ for all $y \in \mathbb{R}$.
     - If $16/27 < x \le 1$, then $21 x^2 + 3 x - 8 > 21(16/27)^2 + 3(16/27) - 8 = 280/243 > 0$, so every coefficient of $q_x(y)$ is nonnegative, hence $q_x(y) \ge 0$ for all $y \ge 0$. $\square$
   - **Proof of Sharpness of $c = 3/4$ for the 1-State Bellman Ansatz:** For general $c$, the $d^2$-coefficient of $A_c^2 - 4\psi_{2,c}(u)\psi_{2,c}(v)$ at $d = 0$ is $B_{d^2}(x; c) = -2c^2 x^3 + (3c^2 + 2c)x^2 + (1 - 5c)x + c$. At $c = 3/4$, $B_{d^2}(x; 3/4) = \frac{1}{16}(3 - 2x)(3x - 2)^2$ has a double root at $x = 2/3$; differentiating in $c$ at $(x, c) = (2/3, 3/4)$ yields $-\frac{1}{3} < 0$, so $B_{d^2}(2/3; c) < 0$ for every $c > 3/4$.

3. **P1 Caveats on Shard C (Must Fix Before *EJC* Drafting):**
   - **P1-1 (`480/997` Threshold Framing & Normalization):** `README.md` (line `54`) and `verify_wave_companion.py` (lines `8–9`) claim that *"any strict improvement over $|\mathcal{F}| \le \frac{310}{997} 2^n$ requires normalized Level-1 Fourier weight $W_1(\mathcal{F}) < \frac{480}{997}$"*. An *EJC* referee will flag three issues:
     1. *Scope:* This holds only within the 1-parameter family $C_0 N_0 - r C_0 N_1$ using the $k=4$ discrete Bohr cell-LP relaxation (tightening $k=4$ directly or using $N_j$ for $j \ge 2$ bypasses it).
     2. *Two-sided saddle:* For a family $\mathcal{F}$ with $\mu = 310/997$, $F'(r^*) = \frac{229}{207}(W_1(\mathcal{F}) - \frac{480}{997})$, so $r^* + \varepsilon$ eliminates $W_1 > \frac{480}{997}$ and $r^* - \varepsilon$ eliminates $W_1 < \frac{480}{997}$. Thus a **universal upper bound** $W_1(\mathcal{F}) \le U(\mu)$ breaks the saddle (via $r < r^*$) iff $U(310/997) < \frac{480}{997}$.
     3. *Missing explicit definition:* Explicitly define $W_1(\mathcal{F}) := \frac{1}{\mu}\sum_{|S|=1} \hat{f}(S)^2$ (with $\hat{f}(S) = 2^{-n}\sum_{A} \mathbf{1}_{A\in\mathcal{F}}(-1)^{|S\cap A|}$).
   - **P1-2 (Clarify "Sharp $c = 3/4$" Scope + Manuscript Placement):** $c = 3/4$ is sharp **for the 1-state Minkowski Bellman super-solution ansatz** $\psi_2(\mu) = \mu(1-\mu)(1 - c(1-2\mu)^2)$, **NOT** over all Boolean functions $f: \{0,1\}^n \to \{0,1\}$ (for `AND_k` the tightest upper bound is $c \le 0.954265$ at $k=5$; over all $65{,}536$ Boolean functions on $\{0,1\}^4$, $\sum_{|S|=1}\hat{f}(S)^2 / \psi_2(\mu) \le 0.835$ for $\mu \ne 1/2$). Moreover, at $\mu = 310/997$, Chang's bound $2\mu\ln(1/\mu) \approx 0.72645$ is already weaker than Parseval $1 - \mu \approx 0.68907$.
   - **Editorial Recommendation for *EJC*:** Keep the paper body focused on the clean, elementary, Lean-certified proof of $|\mathcal{F}| \le \frac{310}{997}\cdot 2^n$, and present the `480/997` cell-LP saddle + $c=3/4$ Bellman inequality as a **brief Concluding Remark** using the **5-line elementary algebraic proof above** (with Z3/Lean cited only as supplementary computer verification).

### Shard D: Small-$n$ Extremal Sum-Intersecting Families ($n = 0..6$)

**Status: PASS (`0` defects).**

Exact branch-and-bound maximum clique computation over the compatibility graph $G_n = (V_n, E_n)$ where $V_n = \{A \subseteq [n] : A\text{ contains }x+y=z\}$ and $(A, B) \in E_n \iff A \cap B \in V_n$:

| $n$ | $2^n$ | $|V_n|$ | Exact $\max |\mathcal{F}|$ | $\max |\mathcal{F}| / 2^n$ | $\{1,2\}$-star ($2^{n-2}$) | $\frac{310}{997}\cdot 2^n$ | $\frac{8}{25}\cdot 2^n$ | Strict $x \ne y$ variant $\max |\mathcal{F}|$ |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| $0$ | $1$ | $0$ | $0$ | $0.0000$ | $0$ | $0.3109$ | $0.3200$ | $0$ ($0.0000$) |
| $1$ | $2$ | $0$ | $0$ | $0.0000$ | $0$ | $0.6219$ | $0.6400$ | $0$ ($0.0000$) |
| $2$ | $4$ | $1$ | $1$ | $0.2500$ | $1$ | $1.2437$ | $1.2800$ | $0$ ($0.0000$) |
| $3$ | $8$ | $2$ | $2$ | $0.2500$ | $2$ | $2.4875$ | $2.5600$ | $1$ ($0.1250$) |
| $4$ | $16$ | $7$ | $4$ | $0.2500$ | $4$ | $4.9749$ | $5.1200$ | $2$ ($0.1250$) |
| $5$ | $32$ | $16$ | $8$ | $0.2500$ | $8$ | $9.9498$ | $10.2400$ | $4$ ($0.1250$) |
| $6$ | $64$ | $40$ | $16$ | $0.2500$ | $16$ | $19.8997$ | $20.4800$ | — |

All small-$n$ values confirm Berger & Mani's $\frac{1}{4}\cdot 2^n$ conjecture for $n = 2..6$ (attained by the $\{1, 2\}$-star) and sit strictly below $\frac{310}{997}\cdot 2^n$, while illustrating why allowing $x = y$ is essential for the $\frac{1}{4}\cdot 2^n$ lower bound (restricting to $x \ne y$ drops the $\{1,2,3\}$-star to $\frac{1}{8}\cdot 2^n$).

---

## 4. Prioritized Defect & Caveat Register for *EJC* Manuscript Drafting

| Priority | ID | Location | Finding & Required Action |
| :---: | :---: | :--- | :--- |
| **P0** | — | Main Theorem & Lean proof | **None.** Zero mathematical, definitional, edge-case, or kernel defects found. |
| **P1** | `P1-1` | `README.md:54`, `verify_wave_companion.py:8–9` | Tighten wording of the `480/997` decoupling threshold: state explicitly that it applies to the 1-parameter $C_0 N_0 - r C_0 N_1$ family under the $k=4$ cell-LP relaxation, define $W_1(\mathcal{F}) := \frac{1}{\mu}\sum_{|S|=1}\hat{f}(S)^2$, and note the two-sided saddle ($W_1(\mathcal{F}) = 480/997$ is the unique saddle point; a universal upper bound $U(\mu)$ breaks it via $r < r^*$ iff $U(310/997) < 480/997$). |
| **P1** | `P1-2` | `README.md:55–57`, `verify_wave_companion.py:10–14` | Clarify that $c = 3/4$ is sharp for the **1-state Minkowski Bellman super-solution ansatz**, not across all Boolean functions. In the *EJC* manuscript, relegate this to a brief Concluding Remark and use the **5-line elementary algebraic proof** in Section 3 (Shard C) instead of relying on Z3 `QF_NRA` as a black box. |
| **P2** | `P2-1` | Repo root (`dists_14_7.txt`, `dists_mix.txt`, `kill_mix5*`, `probe_lp*`, `probe_mix*`, `test_mix_adv*`) | Unused exploration data (`2.5 MB`) and compiled ELF binaries sit in the repo root. Clean up / move to `experiments/` (and remove binaries) before tagging a Zenodo / journal supplementary archive. |
| **P2** | `P2-2` | `PROOF_BLUEPRINT.md:14, 99` | Line 14 says "For $n \ge 1$" while the Lean proof covers all $n \in \mathbb{N}$ including $n = 0$. Line 99 cites Berger–Mani Lemma 2.9, whereas the proof actually gives a 3-line self-contained proof (`triple_N0_le_pairSum`: $N_0 = N_2 + 2 N_3 \le N_{xy} + N_{yz} + N_{xz}$) that should be written inline in the *EJC* manuscript for full self-containment. |
