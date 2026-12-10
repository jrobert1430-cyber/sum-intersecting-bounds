# Proof Blueprint: Improved Upper Bound $|\mathcal{F}| \le \frac{310}{997} \cdot 2^n$ on Sum-Intersecting Families (`arXiv:2304.14167`)

## Main Result

**Theorem (Improved Berger–Mani Bound).**
For every $n \in \mathbb{N}$ and every sum-intersecting family $\mathcal{F} \subseteq 2^{\{1, \dots, n\}}$ (meaning that for all $A, B \in \mathcal{F}$ there exist $x, y, z \in A \cap B$, not necessarily distinct, with $x + y = z$),
$$|\mathcal{F}| \le \frac{310}{997} \cdot 2^n \approx 0.3109328 \cdot 2^n.$$
This strictly improves the published world record $|\mathcal{F}| \le \frac{8}{25} \cdot 2^n = 0.32 \cdot 2^n$ of Berger and Mani (*European J. Combin.* **120** (2024), 103963, `arXiv:2304.14167`, Theorem 1.3), where the conjectured sharp constant is $\frac{1}{4} = 0.25$.

---

## Architecture (100% Finite, Elementary, Pure-`Nat`/`Int`/`Rat`)

The entire proof avoids real analysis, Lebesgue measure, and Dedekind sums by discretizing the random sum-free subset $S^\alpha = \{x \in [n] : \{\alpha x\} \in [1/3, 2/3)\}$ on the exact finite uniform torus $\mathbb{Z}/Q\mathbb{Z}$ with $Q := 3 \cdot n!$ (so $3 x \mid Q$ for every $x \in \{1, \dots, n\}$).

### Part 1: Exact Finite-Torus Sum-Free Distribution
For $n \ge 1$, set $Q = 3 \cdot n! > 0$. For each $r \in \{0, \dots, Q-1\}$ and $x \in \{1, \dots, n\}$, let $d_x := Q / (3 x) \ge 1$ and define the residue class
$$q_x(r) := \left\lfloor \frac{r}{d_x} \right\rfloor \bmod 3 \in \{0, 1, 2\}, \qquad T_r := \{x \in \{1, \dots, n\} : q_x(r) = 1\}.$$

- **Lemma 1.1 (Exact Sum-Freeness of $T_r$).**
  For every $r < Q$, $T_r$ is sum-free: there do not exist $x, y, z \in T_r$ with $x + y = z$.
  *Proof.* For every $x \in [n]$, write $r = m d_x + s$ with $0 \le s < d_x$. Since $3 d_x x = Q$,
  $$3 (2r + 1) x = 2 Q m + 3 (2s + 1) x$$
  with $0 < 3 (2s + 1) x < 2 Q$ (since $2s + 1 \le 2 d_x - 1 < 2 d_x = 2 Q / (3x)$). Writing $m = 3 t + q_x(r)$ gives
  $$3 (2r + 1) x = 6 Q t + 2 Q \cdot q_x(r) + 3 (2s + 1) x,$$
  so $q_x(r) = 1 \iff (2r + 1) x \bmod (2 Q) \in \left(\frac{2 Q}{3}, \frac{4 Q}{3}\right)$ strictly (i.e. $2 Q < 3 ((2r + 1) x \bmod (2 Q)) < 4 Q$).
  If $x, y \in T_r$, let $a = (2r+1)x \bmod (2Q)$ and $b = (2r+1)y \bmod (2Q)$; both satisfy $2Q < 3a < 4Q$ and $2Q < 3b < 4Q$, so $4Q < 3(a + b) < 8Q$. Reducing $a + b \bmod (2Q)$ yields $c = (2r+1)(x+y) \bmod (2Q)$ satisfying either $4Q < 3c < 6Q$ or $0 \le 3c < 2Q$; in neither case is $2Q < 3c < 4Q$, so $x + y \notin T_r$. $\square$

- **Lemma 1.2 (Exact Marginal $\mathbb{E}[X] = k/3$).**
  For every $x \in [n]$, $\#\{r < Q : q_x(r) = 1\} = Q / 3$. Hence for any $S \subseteq [n]$ of size $k$,
  $$\sum_{j=0}^k j \cdot N_j(S) = \frac{k Q}{3}, \qquad N_j(S) := \#\{r < Q : |S \cap T_r| = j\}.$$
  *Proof.* Since $3 d_x \mid Q$, partition $\{0, \dots, Q-1\}$ into $Q/(3 d_x)$ blocks of length $3 d_x$; in each block, $q_x(r) = 1$ on exactly $d_x$ values. $\square$

### Part 2: Finite Walsh–Hadamard LP Bound (`Proposition 2.3` + `Lemma 2.4` over $\mathbb{Z}$)
Work directly on `Fin (2^n)` (bitmasks $A \subseteq [n]$) with exact integer weights, avoiding real numbers:
- Let $D = 310$, $C_0 = 687$, $C_1 = -444$ (representing $c_0 = 687/310$, $c_1 = -444/310 = 3 - 2 c_0$).
- For every $S \subseteq [n]$, define the exact integer scaled Fourier weight
  $$M(S) := (-1)^{|S|} \left( C_0 \cdot N_0(S) + C_1 \cdot N_1(S) \right) \in \mathbb{Z}.$$
- **Theorem 2.1 (Scaled Integer LP Bound).**
  If $M(S) \ge -D Q$ for every $S \subseteq [n]$ and $\mathcal{F} \subseteq 2^{[n]}$ is sum-intersecting, then
  $$(D + C_0) |\mathcal{F}| \le D \cdot 2^n, \quad\text{i.e.,}\quad 997 |\mathcal{F}| \le 310 \cdot 2^n.$$
  *Proof.*
  1. For each fixed $r < Q$ and any $B \subseteq [n]$, define $g_r(B) := \sum_{S \subseteq [n]} (-1)^{|S \cap B|} (-1)^{|S|} \big(C_0 \mathbf{1}_{S \cap T_r = \emptyset} + C_1 \mathbf{1}_{|S \cap T_r| = 1}\big)$.
     Factoring over $i \in [n]$ shows $g_r(B) = 0$ whenever $B \setminus T_r \ne [n] \setminus T_r$, i.e., $g_r(B)$ is supported ONLY on subsets $B$ whose complement $[n] \setminus B \subseteq T_r$ is **sum-free**!
     Explicitly, since $\mathbf{1}_{S \cap T_r = \emptyset} = \prod_{i \in T_r} \mathbf{1}_{i \notin S}$ and $\mathbf{1}_{|S \cap T_r| = 1} = \sum_{u \in T_r} \mathbf{1}_{u \in S} \prod_{i \in T_r \setminus \{u\}} \mathbf{1}_{i \notin S}$:
     - For any subset $U \subseteq T_r$, $\sum_{S : S \cap T_r = U} (-1)^{|S \cap B| + |S|} = (-1)^{|U \cap B| + |U|} \prod_{i \notin T_r} (1 - (-1)^{\mathbf{1}_{i \in B}})$, which equals $0$ unless every $i \notin T_r$ satisfies $i \in B$ (i.e., $[n] \setminus B \subseteq T_r$)!
  2. Therefore, for any $A_1, A_2 \in \mathcal{F}$, since $A_1 \cap A_2$ contains a sum $x + y = z$, its superset $[n] \setminus (A_1 \triangle A_2) \supseteq A_1 \cap A_2$ is NOT sum-free, so $A_1 \triangle A_2$ cannot satisfy $[n] \setminus (A_1 \triangle A_2) \subseteq T_r$!
     Hence $g_r(A_1 \triangle A_2) = 0$ for EVERY $A_1, A_2 \in \mathcal{F}$ and EVERY $r < Q$!
  3. Summing over $A_1, A_2 \in \mathcal{F}$ and $r < Q$ and exchanging the finite sums gives the exact integer Parseval identity:
     $$0 = \sum_{A_1, A_2 \in \mathcal{F}} \sum_{r < Q} g_r(A_1 \triangle A_2) = \sum_{S \subseteq [n]} \left(\sum_{A \in \mathcal{F}} (-1)^{|S \cap A|}\right)^2 M(S).$$
  4. Splitting $S = \emptyset$ (where $M(\emptyset) = C_0 Q$ and $\sum_{A \in \mathcal{F}} 1 = |\mathcal{F}|$) from $S \ne \emptyset$ (where $M(S) \ge -D Q$) and using Parseval $\sum_{S \subseteq [n]} (\sum_{A \in \mathcal{F}} (-1)^{|S \cap A|})^2 = 2^n |\mathcal{F}|$:
     $$0 \ge C_0 Q |\mathcal{F}|^2 - D Q (2^n |\mathcal{F}| - |\mathcal{F}|^2) = Q |\mathcal{F}| \big((D + C_0) |\mathcal{F}| - D \cdot 2^n\big).$$
     Since $Q > 0$, either $|\mathcal{F}| = 0$ or $(D + C_0) |\mathcal{F}| \le D \cdot 2^n$. $\square$

### Part 3: Exact Discrete Bohr Cell-Cover Inequality (Zero Measure Theory!)
For any nonempty $S = \{x_1, \dots, x_k\} \subseteq [n]$ and any tuple $b = (b_1, \dots, b_k) \in \{0, 1, 2\}^k$, define the discrete cell
$$Y_b := \{r < Q : \forall i, \, q_{x_i}(r) = b_i\}, \qquad B_0 := \{r < Q : S \cap T_r = \emptyset\} = \{r < Q : \forall i, \, q_{x_i}(r) \in \{0, 2\}\}.$$
Partition $B_0 = B_0^+ \sqcup B_0^-$ by $q_{x_1}(r) = 0$ vs $q_{x_1}(r) = 2$.

- **Lemma 3.1 (Exact Half-Bohr Symmetry).**
  The involution $\iota(r) = Q - 1 - r$ satisfies $q_x(\iota(r)) = 2 - q_x(r)$ for every $x \in [n]$ and $r < Q$. Hence $\iota$ restricts to a bijection $B_0^+ \leftrightarrow B_0^-$, so $2 |B_0^+| = |B_0| = N_0(S)$.
  *Proof.* Since $3 d_x \mid Q$, writing $r \bmod (3 d_x) = q d_x + s$ ($q \in \{0,1,2\}, 0 \le s < d_x$) yields $(Q - 1 - r) \bmod (3 d_x) = (2 - q) d_x + (d_x - 1 - s)$. $\square$

- **Lemma 3.2 (Exact Discrete Cell Injection).**
  For every $b \in \{0, 1, 2\}^k$, $|Y_b| \le |B_0^+|$, hence $2 |Y_b| \le N_0(S)$.
  *Proof.* If $Y_b = \emptyset$ this is trivial. Otherwise pick $r_0 \in Y_b$ minimizing $u_1(r) := r \bmod d_{x_1}$. Define $\phi(r) := (r + Q - r_0) \bmod Q$, which is injective on $\{0, \dots, Q-1\}$. For every $r \in Y_b$ and every $i$, $r \equiv b_i d_{x_i} + u_i(r) \pmod{3 d_{x_i}}$ and $r_0 \equiv b_i d_{x_i} + u_i(r_0) \pmod{3 d_{x_i}}$, so
  $$\phi(r) \equiv u_i(r) - u_i(r_0) \pmod{3 d_{x_i}}, \qquad -(d_{x_i} - 1) \le u_i(r) - u_i(r_0) \le d_{x_i} - 1.$$
  - If $u_i(r) \ge u_i(r_0)$, then $\phi(r) \bmod (3 d_{x_i}) \in [0, d_{x_i} - 1]$, so $q_{x_i}(\phi(r)) = 0$.
  - If $u_i(r) < u_i(r_0)$, then $\phi(r) \bmod (3 d_{x_i}) \in [2 d_{x_i} + 1, 3 d_{x_i} - 1]$, so $q_{x_i}(\phi(r)) = 2$.
  Thus $\phi(r) \in B_0$, and for $i = 1$ minimality gives $u_1(r) \ge u_1(r_0)$, so $q_{x_1}(\phi(r)) = 0$, i.e. $\phi(r) \in B_0^+$. $\square$

- **Corollary 3.3 (Bohr Cell-Cover Bounds).**
  Summing Lemma 3.2 over the $\binom{k}{j} 2^{k-j}$ cells $Y_b$ with $|\{i : b_i = 1\}| = j$ yields:
  $$2 N_j(S) \le \binom{k}{j} 2^{k-j} N_0(S) \quad (\forall 1 \le j \le k).$$
  In particular:
  - $2 N_k(S) \le N_0(S)$ (for all $k \ge 1$),
  - $N_{k-1}(S) \le k \cdot N_0(S)$ (for all $k \ge 1$),
  - $N_1(S) \le 16 \cdot N_0(S)$ (for $k = 4$).

### Part 4: Elementary Bijection Proof of Shakan's Pairwise Formula (Theorem 2.5)
For any $x, y \in [n]$ with $g = \gcd(x, y)$, $a = x/g$, $b = y/g$ ($\gcd(a, b) = 1$), let $\chi(m) \in \{0, 1, -1\}$ be the mod-3 character ($\chi(0) = 0, \chi(1) = 1, \chi(2) = -1$).

- **Theorem 4.1 (Discrete Shakan Formula).**
  $$9 a b \cdot N_{xy} = Q \cdot (a b + 2 \chi(a b)), \qquad N_{xy} := \#\{r < Q : x \in T_r \land y \in T_r\}.$$
  *Proof.*
  1. Write $Q = 3 a b g K$. Factoring $r = (3 a b u + v) K + s$ ($0 \le u < g, 0 \le v < 3 a b, 0 \le s < K$) gives $N_{xy} = g K \cdot C(a, b)$ where $C(a, b) = \#\{v < 3 a b : \lfloor v/b \rfloor \bmod 3 = 1 \land \lfloor v/a \rfloor \bmod 3 = 1\}$. Thus it suffices to show $3 C(a, b) = a b + 2 \chi(a b)$.
  2. If $3 \mid a$ (so $3 \nmid b$), the bijection $v \mapsto (v + a b) \bmod (3 a b)$ preserves $\lfloor v/b \rfloor \bmod 3 = 1$ and cyclically permutes $\lfloor v/a \rfloor \bmod 3$, so $3 C(a, b) = a b$. Symmetrically if $3 \mid b$.
  3. If $3 \nmid a$ and $3 \nmid b$: parameterize $\{v < 3 a b : \lfloor v/b \rfloor \bmod 3 = 1\}$ by $v = (3k + 1)b + s$ ($0 \le k < a, 0 \le s < b$). For each fixed $s$, since $\gcd(b, a) = 1$, $k \mapsto ((3 b) k + b + s) \bmod (3 a)$ is a bijection from $\{0, \dots, a-1\}$ onto $\{u < 3 a : u \equiv b + s \pmod 3\}$. Thus
     $$C(a, b) = \sum_{s=0}^{b-1} \#\{u \in [a, 2a) : u \equiv b + s \pmod 3\}.$$
     Writing $a = 3 q_a + r_a$, $b = 3 q_b + r_b$ ($r_a, r_b \in \{1, 2\}$), direct 4-case arithmetic gives $3 C(a, b) = a b + 2 \chi(r_a r_b) = a b + 2 \chi(a b)$. $\square$

### Part 5: Universal Verification of $M(S) \ge -310 Q$ for All $S \subseteq [n]$
Set $C_0 = 687$, $C_1 = -444$, $D = 310$. Write $k = |S|$.
1. **$k = 0$:** $N_0 = Q, N_1 = 0 \implies M(\emptyset) = 687 Q \ge -310 Q$.
2. **$k = 1$:** $N_0 = 2Q/3, N_1 = Q/3 \implies M(S) = -(687 \cdot 2Q/3 - 444 \cdot Q/3) = -310 Q$.
3. **$k = 2$:** $N_1 \le 2 Q / 3 \implies M(S) = 687 N_0 - 444 N_1 \ge -444 \cdot 2 Q / 3 = -296 Q \ge -310 Q$.
4. **$k = 3$:**
   - $N_0 + N_1 + N_2 + N_3 = Q$ and $N_1 + 2 N_2 + 3 N_3 = Q \implies N_1 = Q - 2 N_0 + N_3 \ge Q - 2 N_0$.
   - Berger–Mani Lemma 2.9: $N_0 \le N_{xy} + N_{yz} + N_{xz} = \frac{Q}{3} + \frac{2Q}{9}(E(x,y)+E(y,z)+E(x,z)) \le \frac{11}{24} Q$ (since if two pairs have $E = 1/4$ then $S \cong \{1, 4, 16\}$ with sum $9/16$; else $\le 1/4 + 1/7 + 1/7 = 15/28 < 9/16$).
   - Therefore $-M(S) = 687 N_0 - 444 N_1 \le 1575 N_0 - 444 Q \le \left(1575 \cdot \frac{11}{24} - 444\right) Q = \frac{6669}{24} Q < 310 Q$.
5. **$k = 4$:**
   - $\sum_{j=0}^4 (3 - j) N_j = 3 Q - \frac{4}{3} Q = \frac{5}{3} Q \implies 3 N_0 + 2 N_1 - N_4 \le \frac{5}{3} Q$.
   - By Corollary 3.3, $2 N_4 \le N_0$ and $N_1 \le 16 N_0$, giving $15 N_0 + 12 N_1 \le 10 Q$.
   - Exact integer dual combination:
     $$-M(S) = 444 N_1 - 687 N_0 = 31(15 N_0 + 12 N_1) + 72(N_1 - 16 N_0) \le 310 Q.$$
6. **All odd $k \ge 5$:**
   - Pick any 5-subset $S_5 = \{a_1 < a_2 < a_3 < a_4 < a_5\} \subseteq S$; then $N_0(S) \le N_0(S_5)$.
   - Summing $N_0(S_5) \le N_0(T) \le \frac{Q}{3} + \frac{2Q}{9} E(T)$ over all 10 triples $T \subseteq S_5$ gives $10 N_0(S_5) \le \frac{10}{3} Q + \frac{2}{3} Q \cdot E_{\mathrm{tot}}(S_5)$.
   - In $S_5$, the directed ratio-4 graph ($y = 4x$) and ratio-7 graph ($y = 7x$) each have in-deg $\le 1$, out-deg $\le 1$, and are acyclic, so $c_4 \le 4$ and $c_7 \le 4$:
     - If $c_4 = 4$, then $a_{i+1} = 4 a_i$ for $i = 1..4$, so $c_7 = 0$ and all 6 non-adjacent pairs have $E \le 1/16$, giving $E_{\mathrm{tot}} \le 4/4 + 6/16 = 11/8 < 221/140$.
     - If $c_7 = 4$, then $a_{i+1} = 7 a_i$ for $i = 1..4$, so $c_4 = 0$, giving $E_{\mathrm{tot}} \le 4/7 + 6/10 = 41/35 < 221/140$.
     - Otherwise $c_4 \le 3$ and $c_7 \le 3$, and all remaining pairs have $E \le 1/10$, giving $E_{\mathrm{tot}} \le 3/4 + 3/7 + 4/10 = 221/140$.
   - Hence $N_0(S) \le N_0(S_5) \le \frac{307}{700} Q$, so
     $$-M(S) = 687 N_0 - 444 N_1 \le 687 N_0 \le \frac{687 \cdot 307}{700} Q = \frac{210909}{700} Q < 310 Q.$$
7. **All even $k \ge 6$:**
   - $\sum_{j=0}^k (k - 2 - j) N_j = (k - 2) Q - \frac{k}{3} Q = \frac{2(k - 3)}{3} Q \implies (k - 2) N_0 + (k - 3) N_1 - N_{k-1} - 2 N_k \le \frac{2(k - 3)}{3} Q$.
   - By Corollary 3.3, $N_{k-1} \le k N_0$ and $2 N_k \le N_0$, so $(k - 3) N_1 - 3 N_0 \le \frac{2(k - 3)}{3} Q$.
   - Since $k \ge 6 \implies k - 3 \ge 3$, we have $(k - 3)(N_1 - N_0) \le (k - 3) N_1 - 3 N_0 \le \frac{2(k - 3)}{3} Q \implies 3(N_1 - N_0) \le 2 Q$.
   - Therefore:
     $$-M(S) = 444 N_1 - 687 N_0 = 444(N_1 - N_0) - 243 N_0 \le 444 \cdot \frac{2}{3} Q = 296 Q \le 310 Q.$$

Combining Parts 1–5 gives $997 |\mathcal{F}| \le 310 \cdot 2^n$ for every $n \in \mathbb{N}$ and every sum-intersecting family $\mathcal{F} \subseteq 2^{\{1, \dots, n\}}$. $\blacksquare$
