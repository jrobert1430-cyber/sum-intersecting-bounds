# Manuscript Layout, Visual PDF & Dual-Critic QA Sign-Off — DOI-79 (`sum-intersecting-bounds`)

- **Manuscript:** `/home/jrob1/projects/sum-intersecting-bounds/paper/main.tex` & `paper/main.pdf`
- **Target Venue:** *European Journal of Combinatorics (EJC)*
- **QA Date:** 2026-12-11
- **Final Verdict:** **`PASS`**

---

## 1. LaTeX Build & Typography Gate

Compiled via 4-pass `pdflatex` + `bibtex` + `pdflatex` + `pdflatex` (TeX Live 2026), followed by cleanup of temporary build artifacts (`main.{aux,bbl,blg,log,out}`).

| Check | Result |
| :--- | :--- |
| Final Page Count | **19 pages** (A4, `595.276 × 841.89 pts`; eliminated trailing 3-entry stub page 20 via `\setlength{\bibsep}{2pt plus 1pt}`) |
| Compilation Errors | **0** |
| LaTeX / BibTeX Warnings | **0** |
| Overfull `\hbox` | **0** |
| Underfull `\hbox` | **0** |
| Undefined Citations / Cross-References (`??` / `[?]`) | **0** (verified in both `main.log` and `pdftotext main.pdf -`) |
| Duplicate Paragraphs / Blocks | **0** (`111` paragraphs checked; thorough, zero-duplication exposition) |
| Build Directory Hygiene (`paper/`) | Clean (`main.tex`, `main.pdf`, `references.bib` only) |

---

## 2. Visual PDF Inspection (`pdftoppm -png -r 150`)

Every page carrying the title/abstract, figures, tables, code blocks, and bibliography was rendered to `/tmp/doi79_qa/` and visually inspected via `read_file`:

| Element | Page | Visual QA Verdict |
| :--- | :---: | :--- |
| Title, Abstract, MSC/Keywords, Sec. 1 | 1 | **PASS** — clean margins, balanced layout |
| Def. 1.1, Conjecture 1.2, Theorem 1.3, Sec. 1.1 | 2 | **PASS** — clean alignment; `Conjecture 1.2` header now matches `Conjecture~\ref{conj:bm}` |
| Table 1 (small-$n$ exact cliques) & Figure 1 (proof DAG) | 3 | **PASS** — widened Figure 1 (`160 × 65 mm`), zero border collisions, logically faithful DAG arrows (`4a, 4b → 5 → 6 → 7`) |
| Section 2 heading & Lemma 2.1 | 4 | **PASS** — single-line heading, zero underfull `\hbox` |
| Table 2 (7 cardinality regimes) & Proof of Theorem 1.3 | 13 | **PASS** — crisp alignment, zero clipped cells or `\newline` bugs |
| Table 3 (11 Lean theorems) & Section 6 Lean snippet | 14 | **PASS** — proper `\hspace*` indentation on Lean definitions; clean underscore wrapping |
| Table 4 ($W_1$ comparison), Remark 7.2, Reproducibility & AI Disclosure | 18 | **PASS** — clean right margins, clean URL break, 2-line `\`-wrapped shell command, zero orphan heading |
| References (17 entries) | 19 | **PASS** — all 17 references fit cleanly on Page 19 (~70% fill) |

---

## 3. Dual-Critic QA (Rigor Referee + Blind Comprehension Critic)

### 3.1 Independent Python & SymPy Verification (`0` Discrepancies)
- **Headline & Gap Fractions:** Verified $D = 310$, $C_0 = 687$, $C_1 = -444$, $D + C_0 = 997$, $\frac{310}{997} \approx 0.3109328$, $\frac{8}{25} - \frac{310}{997} = \frac{226}{24925} \approx 0.0090672$, $25 \cdot 310 = 7750 < 7976 = 8 \cdot 997$.
- **All 7 Regimes of `weightM_ge_neg_310_Q`:** Verified exact normalized lower bounds and slacks for $k = 0$ ($+687/310$, slack $+997/310$), $k = 1$ ($-1$, tight), $k = 2$ ($-148/155$, slack $+7/155$), $k = 3$ ($-2223/2480$, slack $+257/2480$, $19/42 < 11/24$, $1575\cdot\frac{11}{24}-444 = \frac{6669}{24} = 277.875$), $k = 4$ ($-1$, tight via $31(15 N_0 + 12 N_1) + 72(N_1 - 16 N_0) = 444 N_1 - 687 N_0 \le 310 Q$), odd $k \ge 5$ ($-210909/217000$, slack $+6091/217000$, via $840$-scaled bounds $140, 120, 112, 105$, subcases $1190, 1152, 1228 \le 1228 \Rightarrow \frac{307}{700} Q$), and even $k \ge 6$ ($-148/155$, slack $+7/155$).
- **Table 1 Small-$n$ Exact Clique Search ($n = 0..6$):** Independently recomputed $|V_n|$ (`0, 0, 1, 2, 7, 16, 40`), $\max|\F|$ (`0, 0, 1, 2, 4, 8, 16`), strict $x \ne y$ variant ($n \le 5$: `0, 0, 0, 1, 2, 4`), and both upper bounds to 4 decimals — exact verbatim match.
- **Section 7.1 Saddle ($\frac{480}{997}$) & Section 7.2 5-Line $c = 3/4$ Proof:** Verified symbolically in SymPy with `0` residual: $\alpha(r), \beta(r)$, $p_v = \frac{1}{207}(10,160,0,32,5)$, $r^* = 148/229$, $m^* = -310/687$, $\partial_r F_{\mu^*}(r^*; W_1) = \frac{229}{207}(W_1 - \frac{480}{997})$, $8A(s,d)$, $8A(a,1-a)$, $16(A^2 - 4\psi_2(u)\psi_2(v)) = d^2 q_x(y)$, $\Delta_y(x) = 3x(9x-1)^2(27x-16)$, $q_x$ linear term $> 280/243$ for $x > 16/27$, $B_{d^2}(x; c)$, and $\left.\partial_c B_{d^2}\right|_{(2/3, 3/4)} = -1/3$.
- **Table 4 & Remark 7.2 Numerics:** Independently verified Chang ($0.72645$), Parseval ($0.68907$), Proposition 7.1 ($0.61517$), `1024`-grid Bellman DP fixed point ($0.52973$ at grid point $318/1024 \approx 310/997$), lexicographic Boolean set ($0.44982$), `AND_5` bound ($c \le 0.954265 \le 0.9543$), and exhaustive $n = 4$ Boolean check ($\frac{13312}{15939} \approx 0.835184$).
- **Lean 4.36.0 Identifier & Axiom Audit (`SumIntersectingBounds.lean`):** Confirmed `3,888` LOC, `102` theorems/lemmas, `37` definitions/abbreviations, verbatim match of `Subset`, `Family`, `HasSumInInter`, `IsSumIntersecting`, `famCard`, and exact presence & signatures of all `22` cited Lean identifiers (including all `11` `#print axioms` theorems in Table 3).

### 3.2 Voice Hygiene & P1 Guardrails Verification
- **Rule 6 Voice Hygiene:** `0` stray `!` in prose (only factorial `n!`, `0!` in math mode), `0` banned hype/cheerleading words, `0` internal workflow jargon (`DOI-79`, etc.), `0` unresolved references.
- **Audit Guardrails (`audit/BLIND_CRITIC_AUDIT.md`):**
  - **P1-1 (`480/997` saddle):** Explicitly defines $W_1(\F) := \frac{1}{\mu}\sum_{|S|=1}\tilde{f}(S)^2$, states the two-sided saddle, adds the continuity hypothesis for the exact *if and only if*, and scopes strictly to the one-parameter $(N_0, N_1)$ family under the $k = 4$ cell-LP polytope $\mathcal{P}_4$.
  - **P1-2 ($c = 3/4$ Bellman):** Placed in Concluding Remarks with the self-contained 5-line elementary algebraic proof (Z3 cited only as supplementary check) and explicitly scoped strictly to the one-state Minkowski Bellman super-solution ansatz $\psi_{2,c}$, not all Boolean functions.
  - **Definition & Scope:** Verbatim match to Berger–Mani Definition 1.1 (allowing $x = y$ and diagonal $A = B$), stated and proved for all $n \ge 0$.

---

## 4. Defects Caught and Fixed During QA

| Severity | Location | Defect Caught | Resolution Applied |
| :---: | :--- | :--- | :--- |
| **P1 (Math)** | `main.tex:945` (Remark 7.2) | Exhaustive $n = 4$ Boolean ratio stated as $\le 0.835$, whereas the exact maximum is $\frac{13312}{15939} \approx 0.835184 > 0.835$. | Replaced with exact rational and rounded bound $\le \frac{13312}{15939} \approx 0.8352$. |
| **P1 (Visual)** | `main.tex:137–177` (Figure 1) | Box 3 and Box 5 equations touched/collided with box borders; arrow `Box 5 → Box 6` misrepresented logical dependency (`Prop. 2.4` + `Thm. 5.4` combine to give `Thm. 1.3`). | Widened canvas to `160 × 65 mm` with generous padding in every box and rewired DAG arrows cleanly (`1 → 2 → 3`, `2,3 → 4a,4b → 5 → 6 → 7`). |
| **P1 (Layout)** | `main.tex:975–978` | Three overfull `\hbox` lines (`23.7pt`, `90.0pt`, `78.5pt`) clipped the GitHub URL and `ELAN_TOOLCHAIN=...` command past the right margin. | Added `\PassOptionsToPackage{hyphens}{url}` + `\def\UrlBreaks{\do\/\do-\do\_}`, tightened opening sentence, and wrapped shell command cleanly across two lines with `\`. |
| **P2 (Rigor)** | `main.tex:872` (Sec. 7.1) | "if and only if $U(310/997) < 480/997$" benefits from explicit continuity of $U(\mu)$ at $\mu^*$. | Clarified to "a *continuous* universal upper bound $W_1(\F) \le U(\mu)$". |
| **P2 (Layout/Consistency)** | `main.tex:42,86,181,768–772,14` | Underfull `\hbox` on Sec. 2 heading; `Open Problem 1.2` cited as `Conjecture 1.2`; TeX dropped `\quad` indentation in Lean quote block; 3 references spilled onto stub Page 20. | Shortened Sec. 2 heading to 1 line; switched environment to `conjecture`; replaced `\quad` with `\hspace*{1.2em}`/`\hspace*{2.4em}`; set `\setlength{\bibsep}{2pt plus 1pt}` (clean 19-page finish). |
