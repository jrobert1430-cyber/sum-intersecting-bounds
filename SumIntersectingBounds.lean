/-!
# Improved Upper Bound on Sum-Intersecting Families (`arXiv:2304.14167`)

Standalone `Init`-only Lean 4.36.0 formalization (`0` Mathlib, zero axioms/placeholders/kernel-bypass)
of the improved Berger–Mani upper bound:

  For every `n : Nat` and every sum-intersecting family `F` of subsets of `{1, ..., n}`,
    `997 * famCard F ≤ 310 * 2^n`   (i.e. `|F| ≤ (310/997) * 2^n ≈ 0.3109328 * 2^n < 0.32 * 2^n`).

Reference: A. Berger and N. Mani, *On sum-intersecting families of positive integers*,
European J. Combin. 120 (2024), 103963, arXiv:2304.14167 (published record: `8/25 = 0.32`).
-/

namespace SumIntersectingBounds

/-! ## Section 0: Core Combinatorial Definitions (Exact Match to Berger–Mani Def 1.1) -/

/-- A subset of `{1, ..., n}` is represented as a boolean vector `Fin n → Bool`,
    where index `i : Fin n` encodes the positive integer `i.val + 1 ∈ {1, ..., n}`. -/
abbrev Subset (n : Nat) := Fin n → Bool

/-- A family of subsets of `{1, ..., n}` is represented by its indicator predicate `Subset n → Bool`. -/
abbrev Family (n : Nat) := Subset n → Bool

/-- Two subsets `A, B ⊆ {1, ..., n}` have a sum in their intersection `A ∩ B` iff there exist
    `x, y, z ∈ {1, ..., n}` (not necessarily distinct) all in `A ∩ B` with `x + y = z`. -/
def HasSumInInter {n : Nat} (A B : Subset n) : Prop :=
  ∃ i j k : Fin n,
    A i = true ∧ B i = true ∧
    A j = true ∧ B j = true ∧
    A k = true ∧ B k = true ∧
    (i.val + 1) + (j.val + 1) = (k.val + 1)

/-- Berger–Mani Definition 1.1: `F` is sum-intersecting iff for every `A, B ∈ F`,
    `A ∩ B` contains `x, y, z` with `x + y = z`. -/
def IsSumIntersecting {n : Nat} (F : Family n) : Prop :=
  ∀ A B : Subset n, F A = true → F B = true → HasSumInInter A B

/-- A subset `T ⊆ {1, ..., n}` is sum-free iff no `x, y, z ∈ T` satisfy `x + y = z`. -/
def IsSumFree {n : Nat} (T : Subset n) : Prop :=
  ∀ i j k : Fin n, T i = true → T j = true → T k = true →
    (i.val + 1) + (j.val + 1) ≠ (k.val + 1)

/-! ## Section 1: Exact Finite-Torus Sum-Free Distribution `T_r` on `Z / Q Z` -/

/-- Factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

theorem dvd_fact_of_pos_le {x n : Nat} (hx : 0 < x) (hxn : x ≤ n) : x ∣ fact n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases h : x = k + 1
    · subst h; exact ⟨fact k, rfl⟩
    · have hxk : x ≤ k := by omega
      rcases ih hxk with ⟨q, hq⟩
      exact ⟨(k + 1) * q, by rw [fact, hq]; ac_rfl⟩

/-- Torus size `Q(n) = 3 * n!`. Every `x ∈ {1, ..., n}` satisfies `3 * x ∣ Q(n)`. -/
def torusQ (n : Nat) : Nat := 3 * fact n

theorem torusQ_pos (n : Nat) : 0 < torusQ n :=
  Nat.mul_pos (by decide) (fact_pos n)

theorem three_mul_dvd_torusQ {n x : Nat} (hx : 0 < x) (hxn : x ≤ n) : 3 * x ∣ torusQ n := by
  rcases dvd_fact_of_pos_le hx hxn with ⟨d, hd⟩
  exact ⟨d, by unfold torusQ; rw [hd]; ac_rfl⟩

/-- Step width `d_x = Q / (3 * x)`. -/
def stepD (Q x : Nat) : Nat := Q / (3 * x)

theorem three_mul_stepD_eq {Q x : Nat} (hdvd : 3 * x ∣ Q) : 3 * x * stepD Q x = Q := by
  unfold stepD
  exact Nat.mul_div_cancel' hdvd

theorem stepD_pos {Q x : Nat} (hQ : 0 < Q) (hdvd : 3 * x ∣ Q) : 0 < stepD Q x := by
  have h := three_mul_stepD_eq hdvd
  by_cases h0 : stepD Q x = 0
  · rw [h0, Nat.mul_zero] at h; omega
  · omega

/-- Residue class `q_x(r) = (r / d_x) % 3 ∈ {0, 1, 2}` for `r < Q` and `x ∈ {1, ..., n}`. -/
def qClass (Q x r : Nat) : Nat := (r / stepD Q x) % 3

/-- Sum-free torus subset `T_r = {x ∈ {1, ..., n} : q_x(r) = 1}`. -/
def torusSet (n r : Nat) : Subset n :=
  fun i => decide (qClass (torusQ n) (i.val + 1) r = 1)

/-- Helper: `qClass Q x r = 1` implies `2*Q < 3 * (((2*r + 1) * x) % (2*Q)) < 4*Q`. -/
theorem mod_bounds_of_qClass_eq_one {Q x r : Nat}
    (hQ : 0 < Q) (hx : 0 < x) (hdvd : 3 * x ∣ Q) (hq : qClass Q x r = 1) :
    2 * Q < 3 * (((2 * r + 1) * x) % (2 * Q)) ∧
    3 * (((2 * r + 1) * x) % (2 * Q)) < 4 * Q := by
  let d := stepD Q x
  have hd_pos : 0 < d := stepD_pos hQ hdvd
  have h3xd : 3 * x * d = Q := three_mul_stepD_eq hdvd
  let m := r / d
  let s := r % d
  have hrs : r = m * d + s := by
    have := Nat.div_add_mod r d
    rw [Nat.mul_comm] at this
    exact this.symm
  have hs_lt : s < d := Nat.mod_lt r hd_pos
  have hm_mod : m % 3 = 1 := hq
  let t := m / 3
  have hm_eq : m = 3 * t + 1 := by
    have := Nat.div_add_mod m 3
    omega
  -- Compute `3 * ((2*r + 1) * x) = 6 * Q * t + 2 * Q + 3 * (2*s + 1) * x`
  -- Equivalently `(2*r + 1) * x = (2 * Q) * t + (2 * d * x + (2 * s + 1) * x)`
  have hQ_eq : 3 * (d * x) = Q := by
    calc 3 * (d * x) = 3 * x * d := by ac_rfl
    _ = Q := h3xd
  have hrem_lt : (2 * d + (2 * s + 1)) * x < 2 * Q := by
    have h1 : 2 * d + (2 * s + 1) < 4 * d := by omega
    have h2 : (2 * d + (2 * s + 1)) * x < 4 * d * x := Nat.mul_lt_mul_of_pos_right h1 hx
    have h3 : 4 * d * x ≤ 6 * d * x := by
      have : 4 ≤ 6 := by decide
      exact Nat.mul_le_mul_right x (Nat.mul_le_mul_right d this)
    have h4 : 6 * d * x = 2 * Q := by
      calc 6 * d * x = 2 * (3 * (d * x)) := by ac_rfl
      _ = 2 * Q := by rw [hQ_eq]
    omega
  have hdecomp : (2 * r + 1) * x = (2 * Q) * t + (2 * d + (2 * s + 1)) * x := by
    have hr2 : 2 * r + 1 = 6 * d * t + (2 * d + (2 * s + 1)) := by
      rw [hrs, hm_eq]
      have h1 : (3 * t + 1) * d = 3 * d * t + d := by
        rw [Nat.add_mul, Nat.one_mul]
        have : 3 * t * d = 3 * d * t := by ac_rfl
        omega
      have h2 : 2 * (3 * d * t) = 6 * d * t := by ac_rfl
      omega
    rw [hr2, Nat.add_mul]
    have h6 : 6 * d * t * x = 2 * Q * t := by
      calc 6 * d * t * x = (2 * (3 * (d * x))) * t := by ac_rfl
      _ = 2 * Q * t := by rw [hQ_eq]
    omega
  have hmod_eq : ((2 * r + 1) * x) % (2 * Q) = (2 * d + (2 * s + 1)) * x := by
    rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  rw [hmod_eq]
  have hmul : 3 * ((2 * d + (2 * s + 1)) * x) = 2 * Q + 3 * ((2 * s + 1) * x) := by
    have hL : 3 * ((2 * d + (2 * s + 1)) * x) = 2 * (3 * (d * x)) + 3 * ((2 * s + 1) * x) := by
      rw [Nat.add_mul, Nat.mul_add]
      have : 3 * (2 * d * x) = 2 * (3 * (d * x)) := by ac_rfl
      omega
    rw [hL, hQ_eq]
  have hpos : 0 < 3 * ((2 * s + 1) * x) := by
    have : 0 < (2 * s + 1) * x := Nat.mul_pos (by omega) hx
    omega
  have hlt : 3 * ((2 * s + 1) * x) < 2 * Q := by
    have h1 : 2 * s + 1 < 2 * d := by omega
    have h2 : (2 * s + 1) * x < (2 * d) * x := Nat.mul_lt_mul_of_pos_right h1 hx
    have h3 : 3 * ((2 * d) * x) = 2 * Q := by
      calc 3 * (2 * d * x) = 2 * (3 * (d * x)) := by ac_rfl
      _ = 2 * Q := by rw [hQ_eq]
    omega
  omega

/-- Lemma 1.1: For every `n` and `r`, `torusSet n r` is sum-free. -/
theorem torusSet_isSumFree (n r : Nat) : IsSumFree (torusSet n r) := by
  intro i j k hi hj hk hsum
  have hQ : 0 < torusQ n := torusQ_pos n
  have hqi : qClass (torusQ n) (i.val + 1) r = 1 := of_decide_eq_true hi
  have hqj : qClass (torusQ n) (j.val + 1) r = 1 := of_decide_eq_true hj
  have hqk : qClass (torusQ n) (k.val + 1) r = 1 := of_decide_eq_true hk
  have bi := mod_bounds_of_qClass_eq_one hQ (Nat.succ_pos _)
    (three_mul_dvd_torusQ (Nat.succ_pos _) i.isLt) hqi
  have bj := mod_bounds_of_qClass_eq_one hQ (Nat.succ_pos _)
    (three_mul_dvd_torusQ (Nat.succ_pos _) j.isLt) hqj
  have bk := mod_bounds_of_qClass_eq_one hQ (Nat.succ_pos _)
    (three_mul_dvd_torusQ (Nat.succ_pos _) k.isLt) hqk
  let a := ((2 * r + 1) * (i.val + 1)) % (2 * torusQ n)
  let b := ((2 * r + 1) * (j.val + 1)) % (2 * torusQ n)
  let c := ((2 * r + 1) * (k.val + 1)) % (2 * torusQ n)
  have hbi : 2 * torusQ n < 3 * a ∧ 3 * a < 4 * torusQ n := bi
  have hbj : 2 * torusQ n < 3 * b ∧ 3 * b < 4 * torusQ n := bj
  have hbk : 2 * torusQ n < 3 * c ∧ 3 * c < 4 * torusQ n := bk
  have hc : c = (a + b) % (2 * torusQ n) := by
    show ((2 * r + 1) * (k.val + 1)) % (2 * torusQ n) = _
    rw [← hsum, Nat.mul_add, Nat.add_mod]
  have hab_lt : a + b < 4 * torusQ n := by omega
  by_cases hlt : a + b < 2 * torusQ n
  · rw [Nat.mod_eq_of_lt hlt] at hc; omega
  · have hsub : (a + b) % (2 * torusQ n) = a + b - 2 * torusQ n := by
      have hge : 2 * torusQ n ≤ a + b := by omega
      have h1 : a + b = (a + b - 2 * torusQ n) + 2 * torusQ n := by omega
      conv => lhs; rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at hc
    omega

/-! ## Section 2: Exact Discrete Bohr Symmetry & Cell-Cover Inequality -/

/-- Lemma 3.1: The involution `r ↦ Q - 1 - r` flips `qClass Q x r` to `2 - qClass Q x r`. -/
theorem qClass_flip {Q x r : Nat} (hQ : 0 < Q) (hdvd : 3 * x ∣ Q) (hr : r < Q) :
    qClass Q x (Q - 1 - r) = 2 - qClass Q x r := by
  let d := stepD Q x
  have hd_pos : 0 < d := stepD_pos hQ hdvd
  have h3xd : 3 * x * d = Q := three_mul_stepD_eq hdvd
  let m := r / d
  let s := r % d
  have hs_lt : s < d := Nat.mod_lt r hd_pos
  have hrs : r = m * d + s := by
    have := Nat.div_add_mod r d
    rw [Nat.mul_comm] at this
    exact this.symm
  have hm_lt : m < 3 * x := by
    have : m * d < (3 * x) * d := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hflip : Q - 1 - r = (3 * x - 1 - m) * d + (d - 1 - s) := by
    have hmul : (3 * x - 1 - m) * d + m * d + d = (3 * x) * d := by
      have : (3 * x - 1 - m) + m + 1 = 3 * x := by omega
      calc (3 * x - 1 - m) * d + m * d + d
          = ((3 * x - 1 - m) + m + 1) * d := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        _ = (3 * x) * d := by rw [this]
    omega
  have hdiv : (Q - 1 - r) / d = 3 * x - 1 - m := by
    rw [hflip, Nat.add_comm, Nat.add_mul_div_right _ _ hd_pos,
        Nat.div_eq_of_lt (by omega), Nat.zero_add]
  unfold qClass
  change (Q - 1 - r) / d % 3 = 2 - m % 3
  rw [hdiv]
  have h3 : 3 * x - 1 - m + m + 1 = 3 * x := by omega
  omega

/-- Helper: modular subtraction `(r + Q - r0) % Q` preserves zero/two Bohr membership
    whenever `r` and `r0` lie in the same cell `qClass Q x r = qClass Q x r0`. -/
theorem qClass_sub_mod_ne_one {Q x r r0 : Nat}
    (hQ : 0 < Q) (hdvd : 3 * x ∣ Q) (_hr : r < Q) (hr0 : r0 < Q)
    (hsame : qClass Q x r = qClass Q x r0) :
    qClass Q x ((r + Q - r0) % Q) =
      if r % stepD Q x ≥ r0 % stepD Q x then 0 else 2 := by
  let d := stepD Q x
  have hd_pos : 0 < d := stepD_pos hQ hdvd
  have h3xd : 3 * x * d = Q := three_mul_stepD_eq hdvd
  have h3d_dvd : 3 * d ∣ Q := ⟨x, by rw [← h3xd]; ac_rfl⟩
  have hq_mod : ∀ z : Nat, qClass Q x z = (z % (3 * d)) / d := by
    intro z
    unfold qClass
    change (z / d) % 3 = (z % (3 * d)) / d
    have h1 := Nat.div_add_mod z (3 * d)
    have h2 : z = (z / (3 * d)) * (3 * d) + z % (3 * d) := by
      rw [Nat.mul_comm] at h1; exact h1.symm
    have hdiv : z / d = (z / (3 * d)) * 3 + (z % (3 * d)) / d := by
      conv => lhs; rw [h2]
      have h3 : (z / (3 * d)) * (3 * d) = ((z / (3 * d)) * 3) * d := by ac_rfl
      rw [h3, Nat.add_comm, Nat.add_mul_div_right _ _ hd_pos, Nat.add_comm]
    rw [hdiv, Nat.mul_comm (z / (3 * d)) 3, Nat.mul_add_mod]
    have hlt3 : (z % (3 * d)) / d < 3 := by
      have := Nat.mod_lt z (show 0 < 3 * d by omega)
      exact Nat.div_lt_of_lt_mul (by omega)
    exact Nat.mod_eq_of_lt hlt3
  rw [hq_mod]
  have hmod_cancel : ((r + Q - r0) % Q) % (3 * d) = (r + Q - r0) % (3 * d) :=
    Nat.mod_mod_of_dvd _ h3d_dvd
  rw [hmod_cancel]
  let q := qClass Q x r
  have hq_eq : (r % (3 * d)) / d = q := (hq_mod r).symm
  have hq0_eq : (r0 % (3 * d)) / d = q := by rw [← hq_mod r0, ← hsame]
  let u := r % d
  let u0 := r0 % d
  have hu_lt : u < d := Nat.mod_lt r hd_pos
  have hu0_lt : u0 < d := Nat.mod_lt r0 hd_pos
  have hr_mod : r % (3 * d) = q * d + u := by
    have h1 := Nat.div_add_mod (r % (3 * d)) d
    have h2 : (r % (3 * d)) % d = u := Nat.mod_mod_of_dvd r ⟨3, by ac_rfl⟩
    rw [hq_eq, h2, Nat.mul_comm] at h1
    omega
  have hr0_mod : r0 % (3 * d) = q * d + u0 := by
    have h1 := Nat.div_add_mod (r0 % (3 * d)) d
    have h2 : (r0 % (3 * d)) % d = u0 := Nat.mod_mod_of_dvd r0 ⟨3, by ac_rfl⟩
    rw [hq0_eq, h2, Nat.mul_comm] at h1
    omega
  let A := r / (3 * d)
  let B := r0 / (3 * d)
  have hr_eq : r = A * (3 * d) + (q * d + u) := by
    have h1 : A * (3 * d) + r % (3 * d) = r := by
      have := Nat.div_add_mod r (3 * d)
      rw [Nat.mul_comm] at this; exact this
    rw [hr_mod] at h1; omega
  have hr0_eq : r0 = B * (3 * d) + (q * d + u0) := by
    have h1 : B * (3 * d) + r0 % (3 * d) = r0 := by
      have := Nat.div_add_mod r0 (3 * d)
      rw [Nat.mul_comm] at this; exact this
    rw [hr0_mod] at h1; omega
  have hB_lt : B < x := by
    have : B * (3 * d) < x * (3 * d) := by
      have hx3d : x * (3 * d) = Q := by rw [← h3xd]; ac_rfl
      omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hQ_eq : Q = x * (3 * d) := by rw [← h3xd]; ac_rfl
  split
  · rename_i hge
    have hge' : u ≥ u0 := hge
    have hdiff : r + Q - r0 = (A + x - B) * (3 * d) + (u - u0) := by
      have h1 : (A + x - B) * (3 * d) + B * (3 * d) = A * (3 * d) + x * (3 * d) := by
        rw [← Nat.add_mul, ← Nat.add_mul]
        congr 1
        exact Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt hB_lt) (Nat.le_add_left x A))
      omega
    rw [hdiff, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    exact Nat.div_eq_of_lt (by omega)
  · rename_i hlt
    have hlt' : u < u0 := Nat.lt_of_not_ge hlt
    have hdiff : r + Q - r0 = (A + x - 1 - B) * (3 * d) + (2 * d + (d + u - u0)) := by
      have h1 : (A + x - 1 - B) * (3 * d) + B * (3 * d) + 3 * d = A * (3 * d) + x * (3 * d) := by
        have hBx : B + 1 ≤ x := hB_lt
        have hAx : B ≤ A + x - 1 := by
          have : B + 1 ≤ A + x := Nat.le_trans hBx (Nat.le_add_left x A)
          exact Nat.le_sub_of_add_le this
        have hsum : (A + x - 1 - B) + B + 1 = A + x := by
          rw [Nat.sub_add_cancel hAx]
          exact Nat.sub_add_cancel (Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le B) hB_lt)) (Nat.le_add_left x A))
        calc (A + x - 1 - B) * (3 * d) + B * (3 * d) + 3 * d
            = ((A + x - 1 - B) + B + 1) * (3 * d) := by
              rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          _ = (A + x) * (3 * d) := by rw [hsum]
          _ = A * (3 * d) + x * (3 * d) := by rw [Nat.add_mul]
      omega
    have hrem_lt : 2 * d + (d + u - u0) < 3 * d := by omega
    rw [hdiff, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
    have hdiv2 : (2 * d + (d + u - u0)) / d = 2 := by
      have h1 : 2 * d + (d + u - u0) = (d + u - u0) + 2 * d := by omega
      rw [h1, Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    exact hdiv2

/-! ## Section 3: Finite Range Counting, Marginals, and Bohr Cell-Cover Corollaries -/

def rangeSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => rangeSum m f + f m

def rangeCount (m : Nat) (p : Nat → Bool) : Nat :=
  rangeSum m (fun r => if p r then 1 else 0)

theorem rangeSum_congr {m : Nat} {f g : Nat → Nat} (h : ∀ r, r < m → f r = g r) :
    rangeSum m f = rangeSum m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [rangeSum]
    rw [ih (fun r hr => h r (Nat.lt_succ_of_lt hr)), h k (Nat.lt_succ_self k)]

theorem rangeCount_congr {m : Nat} {p q : Nat → Bool} (h : ∀ r, r < m → p r = q r) :
    rangeCount m p = rangeCount m q :=
  rangeSum_congr (fun r hr => by rw [h r hr])

theorem rangeSum_add (m : Nat) (f g : Nat → Nat) :
    rangeSum m (fun r => f r + g r) = rangeSum m f + rangeSum m g := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [rangeSum, ih]; omega

theorem rangeSum_const (m c : Nat) : rangeSum m (fun _ => c) = m * c := by
  induction m with
  | zero => simp [rangeSum]
  | succ k ih => simp only [rangeSum, ih, Nat.succ_mul]

theorem rangeSum_mul_left (m c : Nat) (f : Nat → Nat) :
    rangeSum m (fun r => c * f r) = c * rangeSum m f := by
  induction m with
  | zero => simp [rangeSum]
  | succ k ih => simp only [rangeSum, ih, Nat.mul_add]

theorem rangeSum_le_rangeSum {m : Nat} {f g : Nat → Nat} (h : ∀ r, r < m → f r ≤ g r) :
    rangeSum m f ≤ rangeSum m g := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [rangeSum]
    exact Nat.add_le_add (ih (fun r hr => h r (Nat.lt_succ_of_lt hr))) (h k (Nat.lt_succ_self k))

theorem rangeSum_swap (m n : Nat) (f : Nat → Nat → Nat) :
    rangeSum m (fun i => rangeSum n (fun j => f i j)) =
    rangeSum n (fun j => rangeSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [rangeSum]
    induction n with
    | zero => rfl
    | succ k ih => rw [rangeSum, ← ih]
  | succ k ih =>
    simp only [rangeSum, ih, ← rangeSum_add]

theorem rangeSum_mul_split (a b : Nat) (f : Nat → Nat) :
    rangeSum (a * b) f = rangeSum a (fun q => rangeSum b (fun s => f (q * b + s))) := by
  induction a with
  | zero => simp [rangeSum]
  | succ k ih =>
    rw [Nat.succ_mul]
    have hsplit : ∀ x y (g : Nat → Nat),
        rangeSum (x + y) g = rangeSum x g + rangeSum y (fun s => g (x + s)) := by
      intro x y g
      induction y with
      | zero => simp [rangeSum]
      | succ j ihj =>
        rw [Nat.add_succ, rangeSum, ihj, rangeSum, Nat.add_assoc]
    rw [hsplit (k * b) b f, ih, rangeSum]

theorem rangeCount_split_bool (m : Nat) (p q : Nat → Bool) :
    rangeCount m p =
    rangeCount m (fun r => p r && q r) + rangeCount m (fun r => p r && !(q r)) := by
  unfold rangeCount
  rw [← rangeSum_add]
  apply rangeSum_congr
  intro r _
  cases hp : p r <;> cases hq : q r <;> simp [hp, hq]

theorem rangeCount_le_of_imp {m : Nat} {p q : Nat → Bool}
    (h : ∀ r, r < m → p r = true → q r = true) :
    rangeCount m p ≤ rangeCount m q := by
  apply rangeSum_le_rangeSum
  intro r hr
  cases hp : p r with
  | false => exact Nat.zero_le _
  | true => rw [h r hr hp]; exact Nat.le_refl 1

/-- Indicator removal on `rangeCount`: clearing one true position drops `rangeCount` by 1. -/
theorem rangeCount_clear_one {m k : Nat} {q : Nat → Bool} (hk : k < m) (hq : q k = true) :
    rangeCount m (fun r => q r && decide (r ≠ k)) + 1 = rangeCount m q := by
  unfold rangeCount
  induction m with
  | zero => omega
  | succ n ih =>
    simp only [rangeSum]
    by_cases hkn : k = n
    · subst hkn
      have heq : rangeSum k (fun r => if (q r && decide (r ≠ k)) = true then 1 else 0) =
                 rangeSum k (fun r => if q r = true then 1 else 0) := by
        apply rangeSum_congr
        intro r hr
        have hne : decide (r ≠ k) = true := decide_eq_true (by omega)
        rw [hne, Bool.and_true]
      change (rangeSum k (fun r => if (q r && decide (r ≠ k)) = true then 1 else 0) +
              (if (q k && decide (k ≠ k)) = true then 1 else 0)) + 1 =
             rangeSum k (fun r => if q r = true then 1 else 0) + (if q k = true then 1 else 0)
      rw [heq, hq]; simp
    · have hk' : k < n := by omega
      have hne : decide (n ≠ k) = true := decide_eq_true (by omega)
      have hih := ih hk'
      unfold rangeCount at hih
      dsimp only at hih
      change (rangeSum n (fun r => if (q r && decide (r ≠ k)) = true then 1 else 0) +
              (if (q n && decide (n ≠ k)) = true then 1 else 0)) + 1 =
             rangeSum n (fun r => if q r = true then 1 else 0) + (if q n = true then 1 else 0)
      rw [hne, Bool.and_true]
      omega

/-- Injection inequality for `rangeCount` (pure induction on `m1`, zero list machinery). -/
theorem rangeCount_le_of_inj {m1 m2 : Nat} {p q : Nat → Bool} (φ : Nat → Nat)
    (hmap : ∀ r, r < m1 → p r = true → φ r < m2 ∧ q (φ r) = true)
    (hinj : ∀ r1 r2, r1 < m1 → r2 < m1 → p r1 = true → p r2 = true → φ r1 = φ r2 → r1 = r2) :
    rangeCount m1 p ≤ rangeCount m2 q := by
  induction m1 generalizing q with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    unfold rangeCount
    simp only [rangeSum]
    cases hpk : p k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih
        (fun r hr hp => hmap r (Nat.lt_succ_of_lt hr) hp)
        (fun r1 r2 h1 h2 hp1 hp2 heq =>
          hinj r1 r2 (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2) hp1 hp2 heq)
    | true =>
      simp only [↓reduceIte]
      have hfk := hmap k (Nat.lt_succ_self k) hpk
      let q' : Nat → Bool := fun y => q y && decide (y ≠ φ k)
      have hstep : rangeCount k p ≤ rangeCount m2 q' :=
        ih
          (fun r hr hp => by
            have hfr := hmap r (Nat.lt_succ_of_lt hr) hp
            refine ⟨hfr.1, ?_⟩
            have hne : φ r ≠ φ k := by
              intro heq
              have := hinj r k (Nat.lt_succ_of_lt hr) (Nat.lt_succ_self k) hp hpk heq
              omega
            simp [q', hfr.2, hne])
          (fun r1 r2 h1 h2 hp1 hp2 heq =>
            hinj r1 r2 (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2) hp1 hp2 heq)
      have hdrop : rangeCount m2 q' + 1 = rangeCount m2 q :=
        rangeCount_clear_one hfk.1 hfk.2
      unfold rangeCount at hstep hdrop
      omega

theorem rangeCount_eq_of_bij {m : Nat} {p q : Nat → Bool} (φ ψ : Nat → Nat)
    (h1 : ∀ r, r < m → p r = true → φ r < m ∧ q (φ r) = true ∧ ψ (φ r) = r)
    (h2 : ∀ r, r < m → q r = true → ψ r < m ∧ p (ψ r) = true ∧ φ (ψ r) = r) :
    rangeCount m p = rangeCount m q := by
  apply Nat.le_antisymm
  · exact rangeCount_le_of_inj φ
      (fun r hr hp => ⟨(h1 r hr hp).1, (h1 r hr hp).2.1⟩)
      (fun r1 r2 h1' h2' hp1 hp2 heq => by
        have a1 := (h1 r1 h1' hp1).2.2
        have a2 := (h1 r2 h2' hp2).2.2
        rw [heq] at a1; omega)
  · exact rangeCount_le_of_inj ψ
      (fun r hr hq => ⟨(h2 r hr hq).1, (h2 r hr hq).2.1⟩)
      (fun r1 r2 h1' h2' hq1 hq2 heq => by
        have a1 := (h2 r1 h1' hq1).2.2
        have a2 := (h2 r2 h2' hq2).2.2
        rw [heq] at a1; omega)

/-- Every nonempty predicate on `{0, ..., m-1}` attains a minimum of any `key : Nat → Nat`. -/
theorem exists_min_in_range {m : Nat} {p : Nat → Bool} (key : Nat → Nat)
    (hne : ∃ r, r < m ∧ p r = true) :
    ∃ r0, r0 < m ∧ p r0 = true ∧ ∀ r, r < m → p r = true → key r0 ≤ key r := by
  induction m with
  | zero => rcases hne with ⟨r, hr, _⟩; omega
  | succ k ih =>
    by_cases hprev : ∃ r, r < k ∧ p r = true
    · rcases ih hprev with ⟨r0, hr0_lt, hr0_p, hr0_min⟩
      cases hpk : p k with
      | false =>
        refine ⟨r0, Nat.lt_succ_of_lt hr0_lt, hr0_p, ?_⟩
        intro r hr hpr
        by_cases hrk : r = k
        · subst hrk; rw [hpk] at hpr; cases hpr
        · exact hr0_min r (by omega) hpr
      | true =>
        by_cases hle : key r0 ≤ key k
        · refine ⟨r0, Nat.lt_succ_of_lt hr0_lt, hr0_p, ?_⟩
          intro r hr hpr
          by_cases hrk : r = k
          · subst hrk; exact hle
          · exact hr0_min r (by omega) hpr
        · refine ⟨k, Nat.lt_succ_self k, hpk, ?_⟩
          intro r hr hpr
          by_cases hrk : r = k
          · subst hrk; exact Nat.le_refl _
          · have := hr0_min r (by omega) hpr; omega
    · rcases hne with ⟨r, hr, hpr⟩
      have hrk : r = k := by
        cases Classical.em (r = k) with
        | inl h => exact h
        | inr hne' => exact False.elim (hprev ⟨r, by omega, hpr⟩)
      subst hrk
      refine ⟨r, Nat.lt_succ_self r, hpr, ?_⟩
      intro r' hr' hpr'
      by_cases heq : r' = r
      · subst heq; exact Nat.le_refl _
      · exfalso; exact hprev ⟨r', by omega, hpr'⟩

/-- Modular shift `r ↦ (r + d) % Q` increments `qClass Q x r` by 1 mod 3. -/
theorem qClass_add_stepD_mod {Q x r : Nat} (hQ : 0 < Q) (hdvd : 3 * x ∣ Q) (_hr : r < Q) :
    qClass Q x ((r + stepD Q x) % Q) = (qClass Q x r + 1) % 3 := by
  let d := stepD Q x
  have hd_pos : 0 < d := stepD_pos hQ hdvd
  have h3xd : 3 * x * d = Q := three_mul_stepD_eq hdvd
  have h3d_dvd : 3 * d ∣ Q := ⟨x, by rw [← h3xd]; ac_rfl⟩
  have hq_mod : ∀ z : Nat, qClass Q x z = (z % (3 * d)) / d := by
    intro z
    unfold qClass
    change (z / d) % 3 = (z % (3 * d)) / d
    have h1 := Nat.div_add_mod z (3 * d)
    have h2 : z = (z / (3 * d)) * (3 * d) + z % (3 * d) := by
      rw [Nat.mul_comm] at h1; exact h1.symm
    have hdiv : z / d = (z / (3 * d)) * 3 + (z % (3 * d)) / d := by
      conv => lhs; rw [h2]
      have h3 : (z / (3 * d)) * (3 * d) = ((z / (3 * d)) * 3) * d := by ac_rfl
      rw [h3, Nat.add_comm, Nat.add_mul_div_right _ _ hd_pos, Nat.add_comm]
    rw [hdiv, Nat.mul_comm (z / (3 * d)) 3, Nat.mul_add_mod]
    have hlt3 : (z % (3 * d)) / d < 3 := by
      have := Nat.mod_lt z (show 0 < 3 * d by omega)
      exact Nat.div_lt_of_lt_mul (by omega)
    exact Nat.mod_eq_of_lt hlt3
  rw [hq_mod, Nat.mod_mod_of_dvd _ h3d_dvd]
  have h1 := Nat.div_add_mod r (3 * d)
  let q := (r % (3 * d)) / d
  let s := r % d
  have hs_lt : s < d := Nat.mod_lt r hd_pos
  have hq_eq : q = qClass Q x r := (hq_mod r).symm
  have hq_lt : q < 3 := by rw [hq_eq]; exact Nat.mod_lt _ (by decide)
  have hrmod : r % (3 * d) = q * d + s := by
    have h2 := Nat.div_add_mod (r % (3 * d)) d
    have h3 : (r % (3 * d)) % d = s := Nat.mod_mod_of_dvd r ⟨3, by ac_rfl⟩
    rw [h3, Nat.mul_comm] at h2; dsimp [q]; omega
  have hadd_mod : (r + d) % (3 * d) = (q * d + s + d) % (3 * d) := by
    rw [Nat.add_mod, hrmod, Nat.mod_eq_of_lt (show d < 3 * d by omega)]
  rw [hadd_mod, ← hq_eq]
  have hqcases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hqcases with hq0 | hq1 | hq2
  · rw [hq0]
    have hlt : 0 * d + s + d < 3 * d := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hrewrite : 0 * d + s + d = s + 1 * d := by omega
    rw [hrewrite, Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_of_lt hs_lt]
  · rw [hq1]
    have hlt : 1 * d + s + d < 3 * d := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hrewrite : 1 * d + s + d = s + 2 * d := by omega
    rw [hrewrite, Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_of_lt hs_lt]
  · rw [hq2]
    have hrewrite : 2 * d + s + d = s + 1 * (3 * d) := by omega
    rw [hrewrite, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt hs_lt]

/-- Lemma 1.2 (Pointwise Exact Marginal): `3 * #{r < Q : q_x(r) = 1} = Q`. -/
theorem three_mul_rangeCount_qClass_eq_one {Q x : Nat} (hQ : 0 < Q) (hdvd : 3 * x ∣ Q) :
    3 * rangeCount Q (fun r => decide (qClass Q x r = 1)) = Q := by
  let d := stepD Q x
  have hd_pos : 0 < d := stepD_pos hQ hdvd
  have h3xd : 3 * x * d = Q := three_mul_stepD_eq hdvd
  have hd_lt : d < Q := by
    have hx : 1 ≤ x := by
      by_cases h0 : x = 0
      · subst h0; simp at h3xd; omega
      · omega
    have : 1 * d < 3 * x * d := Nat.mul_lt_mul_of_pos_right (by omega) hd_pos
    omega
  have hshift : ∀ c : Nat, c < 3 →
      rangeCount Q (fun r => decide (qClass Q x r = c)) =
      rangeCount Q (fun r => decide (qClass Q x r = (c + 1) % 3)) := by
    intro c hc
    apply rangeCount_eq_of_bij (fun r => (r + d) % Q) (fun r => (r + Q - d) % Q)
    · intro r hr hp
      have hqc : qClass Q x r = c := of_decide_eq_true hp
      refine ⟨Nat.mod_lt _ hQ, ?_, ?_⟩
      · rw [decide_eq_true_eq, qClass_add_stepD_mod hQ hdvd hr, hqc]
      · by_cases hlt : r + d < Q
        · rw [Nat.mod_eq_of_lt hlt]
          have : r + d + Q - d = r + Q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · have hsub : (r + d) % Q = r + d - Q := by
            have h1 : r + d = (r + d - Q) + Q := by omega
            conv => lhs; rw [h1]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub]
          have : r + d - Q + Q - d = r := by omega
          rw [this, Nat.mod_eq_of_lt hr]
    · intro r hr hq
      have hqr : qClass Q x r = (c + 1) % 3 := of_decide_eq_true hq
      have hback_lt : (r + Q - d) % Q < Q := Nat.mod_lt _ hQ
      have hback_inv : ((r + Q - d) % Q + d) % Q = r := by
        by_cases hge : d ≤ r
        · have hsub : (r + Q - d) % Q = r - d := by
            have h1 : r + Q - d = (r - d) + Q := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub]
          have : r - d + d = r := by omega
          rw [this, Nat.mod_eq_of_lt hr]
        · have hlt' : r + Q - d < Q := by omega
          rw [Nat.mod_eq_of_lt hlt']
          have : r + Q - d + d = r + Q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      refine ⟨hback_lt, ?_, hback_inv⟩
      have hstep := qClass_add_stepD_mod hQ hdvd hback_lt
      change qClass Q x (((r + Q - d) % Q + d) % Q) = _ at hstep
      rw [hback_inv, hqr] at hstep
      have hlt3 : qClass Q x ((r + Q - d) % Q) < 3 := Nat.mod_lt _ (by decide)
      rw [decide_eq_true_eq]
      omega
  have hc01 := hshift 0 (by decide)
  have hc12 := hshift 1 (by decide)
  simp only [Nat.reduceAdd, Nat.reduceMod] at hc01 hc12
  have htot : rangeCount Q (fun r => decide (qClass Q x r = 0)) +
              rangeCount Q (fun r => decide (qClass Q x r = 1)) +
              rangeCount Q (fun r => decide (qClass Q x r = 2)) = Q := by
    unfold rangeCount
    rw [← rangeSum_add, ← rangeSum_add]
    have h1 : rangeSum Q (fun r =>
        (if decide (qClass Q x r = 0) = true then 1 else 0) +
        (if decide (qClass Q x r = 1) = true then 1 else 0) +
        (if decide (qClass Q x r = 2) = true then 1 else 0)) = rangeSum Q (fun _ => 1) := by
      apply rangeSum_congr
      intro r _
      have hlt3 : qClass Q x r < 3 := Nat.mod_lt _ (by decide)
      have : qClass Q x r = 0 ∨ qClass Q x r = 1 ∨ qClass Q x r = 2 := by omega
      rcases this with h | h | h <;> simp [h]
    rw [h1, rangeSum_const, Nat.mul_one]
  omega

/-- Cardinality of a subset `S : Subset n`, defined via `rangeCount n`. -/
def subCard {n : Nat} (S : Subset n) : Nat :=
  rangeCount n (fun i => if h : i < n then S ⟨i, h⟩ else false)

/-- Intersection of two subsets. -/
def interSubset {n : Nat} (S T : Subset n) : Subset n :=
  fun i => S i && T i

/-- Intersection cardinality `|S ∩ T|`. -/
def interCard {n : Nat} (S T : Subset n) : Nat :=
  subCard (interSubset S T)

theorem interCard_le_subCard {n : Nat} (S T : Subset n) : interCard S T ≤ subCard S := by
  apply rangeCount_le_of_imp
  intro i hi h
  simp only [hi, ↓reduceDIte, interSubset, Bool.and_eq_true] at h ⊢
  exact h.1

/-- `N_j(S) = #{r < Q(n) : |S ∩ T_r| = j}`. -/
def countN (n : Nat) (S : Subset n) (j : Nat) : Nat :=
  rangeCount (torusQ n) (fun r => decide (interCard S (torusSet n r) = j))

/-- Exact marginal sum: `3 * ∑_{r < Q} |S ∩ T_r| = |S| * Q`. -/
theorem three_mul_sum_interCard (n : Nat) (S : Subset n) :
    3 * rangeSum (torusQ n) (fun r => interCard S (torusSet n r)) =
    subCard S * torusQ n := by
  unfold interCard subCard interSubset rangeCount
  rw [rangeSum_swap]
  rw [← rangeSum_mul_left]
  have hinner : rangeSum n (fun i =>
      3 * rangeSum (torusQ n) (fun r =>
        if (if h : i < n then S ⟨i, h⟩ && torusSet n r ⟨i, h⟩ else false) = true then 1 else 0)) =
      rangeSum n (fun i =>
        (if (if h : i < n then S ⟨i, h⟩ else false) = true then 1 else 0) * torusQ n) := by
    apply rangeSum_congr
    intro i hi
    simp only [hi, ↓reduceDIte]
    cases hSi : S ⟨i, hi⟩ with
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
      rw [rangeSum_const, Nat.mul_zero, Nat.mul_zero]
    | true =>
      simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]
      exact three_mul_rangeCount_qClass_eq_one (torusQ_pos n)
        (three_mul_dvd_torusQ (Nat.succ_pos i) hi)
  rw [hinner]
  have hmul : ∀ m (f : Nat → Nat) (c : Nat),
      rangeSum m (fun i => f i * c) = rangeSum m f * c := by
    intro m f c
    induction m with
    | zero => simp [rangeSum]
    | succ k ih => simp only [rangeSum, ih, Nat.add_mul]
  exact hmul n _ (torusQ n)

/-- `interCard S T = 0` iff for every `i` with `S i = true`, `T i = false`. -/
theorem interCard_eq_zero_iff {n : Nat} (S T : Subset n) :
    interCard S T = 0 ↔ ∀ i : Fin n, S i = true → T i = false := by
  have haux : ∀ m (p : Nat → Bool), rangeCount m p = 0 ↔ ∀ i, i < m → p i = false := by
    intro m p
    induction m with
    | zero => simp [rangeCount, rangeSum]
    | succ k ih =>
      simp only [rangeCount, rangeSum]
      constructor
      · intro h i hi
        have h1 : rangeCount k p = 0 := by unfold rangeCount; omega
        have h2 : (if p k = true then 1 else 0) = 0 := by omega
        by_cases hik : i = k
        · subst hik; cases hpk : p i with | false => rfl | true => rw [hpk] at h2; simp at h2
        · exact (ih.mp h1) i (by omega)
      · intro h
        have h1 := ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))
        have h2 := h k (Nat.lt_succ_self k)
        unfold rangeCount at h1
        simp [h1, h2]
  constructor
  · intro h i hSi
    have h0 := (haux n _).mp h i.val i.isLt
    simp only [i.isLt, ↓reduceDIte, interSubset, hSi, Bool.true_and] at h0
    exact h0
  · intro h
    apply (haux n _).mpr
    intro i hi
    simp only [hi, ↓reduceDIte, interSubset]
    cases hSi : S ⟨i, hi⟩ with
    | false => rfl
    | true => simp [h ⟨i, hi⟩ hSi]

/-- If `subCard S > 0`, then `S` has at least one element `i : Fin n`. -/
theorem exists_mem_of_subCard_pos {n : Nat} {S : Subset n} (hpos : 0 < subCard S) :
    ∃ i : Fin n, S i = true := by
  have haux : ∀ m (p : Nat → Bool), 0 < rangeCount m p → ∃ i, i < m ∧ p i = true := by
    intro m p h
    induction m with
    | zero => simp [rangeCount, rangeSum] at h
    | succ k ih =>
      simp only [rangeCount, rangeSum] at h
      cases hpk : p k with
      | true => exact ⟨k, Nat.lt_succ_self k, hpk⟩
      | false =>
        rw [hpk] at h
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
        rcases ih (by unfold rangeCount; omega) with ⟨i, hi, hpi⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩
  rcases haux n _ hpos with ⟨i, hi, hSi⟩
  simp only [hi, ↓reduceDIte] at hSi
  exact ⟨⟨i, hi⟩, hSi⟩

/-- Discrete Bohr cell `Y_b(S) = {r < Q : ∀ i ∈ S, q_{i+1}(r) = b i}`. -/
def inCell (n : Nat) (S : Subset n) (b : Fin n → Nat) (r : Nat) : Bool :=
  decide (∀ i : Fin n, S i = true → qClass (torusQ n) (i.val + 1) r = b i)

/-- Lemma 3.1 + 3.2 Combined (Discrete Bohr Cell Bound):
    For every nonempty `S : Subset n` and every `b : Fin n → Nat`, `2 * |Y_b| ≤ N_0(S)`. -/
theorem two_mul_cell_le_N0 {n : Nat} (S : Subset n) (hpos : 0 < subCard S) (b : Fin n → Nat) :
    2 * rangeCount (torusQ n) (inCell n S b) ≤ countN n S 0 := by
  rcases exists_mem_of_subCard_pos hpos with ⟨i1, hi1⟩
  let Q := torusQ n
  have hQ : 0 < Q := torusQ_pos n
  let p0 : Nat → Bool := fun r =>
    decide (interCard S (torusSet n r) = 0) && decide (qClass Q (i1.val + 1) r = 0)
  let p2 : Nat → Bool := fun r =>
    decide (interCard S (torusSet n r) = 0) && decide (qClass Q (i1.val + 1) r = 2)
  -- Step 1: `countN n S 0 = rangeCount Q p0 + rangeCount Q p2`
  have hsplit : countN n S 0 = rangeCount Q p0 + rangeCount Q p2 := by
    unfold countN
    rw [rangeCount_split_bool Q _ (fun r => decide (qClass Q (i1.val + 1) r = 0))]
    congr 1
    apply rangeCount_congr
    intro r _
    cases h0 : decide (interCard S (torusSet n r) = 0) with
    | false => simp [p2, h0]
    | true =>
      have hinter : interCard S (torusSet n r) = 0 := of_decide_eq_true h0
      have hne1 : qClass Q (i1.val + 1) r ≠ 1 := by
        have hf := (interCard_eq_zero_iff S (torusSet n r)).mp hinter i1 hi1
        unfold torusSet at hf
        exact of_decide_eq_false hf
      have hlt3 : qClass Q (i1.val + 1) r < 3 := Nat.mod_lt _ (by decide)
      simp only [p2, h0, Bool.true_and]
      have : qClass Q (i1.val + 1) r = 0 ∨ qClass Q (i1.val + 1) r = 2 := by omega
      rcases this with h | h <;> simp [h]
  -- Step 2: Half-Bohr symmetry `rangeCount Q p0 = rangeCount Q p2` via `r ↦ Q - 1 - r`
  have hhalf : rangeCount Q p0 = rangeCount Q p2 := by
    let ι : Nat → Nat := fun r => Q - 1 - r
    have hflip0 : ∀ r, r < Q → interCard S (torusSet n r) = 0 →
        interCard S (torusSet n (ι r)) = 0 := by
      intro r hr h0
      apply (interCard_eq_zero_iff S _).mpr
      intro i hSi
      have hf := (interCard_eq_zero_iff S _).mp h0 i hSi
      unfold torusSet at hf ⊢
      have hne1 : qClass Q (i.val + 1) r ≠ 1 := of_decide_eq_false hf
      have hfl := qClass_flip hQ (three_mul_dvd_torusQ (Nat.succ_pos i.val) i.isLt) hr
      have hlt3 : qClass Q (i.val + 1) r < 3 := Nat.mod_lt _ (by decide)
      change decide (qClass Q (i.val + 1) (Q - 1 - r) = 1) = false
      exact decide_eq_false (by rw [hfl]; dsimp [Q] at hne1 hlt3 ⊢; omega)
    apply rangeCount_eq_of_bij ι ι
    · intro r hr hp
      simp only [p0, Bool.and_eq_true, decide_eq_true_eq] at hp
      have hfl := qClass_flip hQ (three_mul_dvd_torusQ (Nat.succ_pos i1.val) i1.isLt) hr
      refine ⟨by dsimp [ι]; omega, ?_, by dsimp [ι]; omega⟩
      simp only [p2, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hflip0 r hr hp.1, by dsimp [ι]; rw [hfl, hp.2]⟩
    · intro r hr hp
      simp only [p2, Bool.and_eq_true, decide_eq_true_eq] at hp
      have hfl := qClass_flip hQ (three_mul_dvd_torusQ (Nat.succ_pos i1.val) i1.isLt) hr
      refine ⟨by dsimp [ι]; omega, ?_, by dsimp [ι]; omega⟩
      simp only [p0, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hflip0 r hr hp.1, by dsimp [ι]; rw [hfl, hp.2]⟩
  -- Step 3: Cell injection `rangeCount Q (inCell n S b) ≤ rangeCount Q p0`
  have hcell : rangeCount Q (inCell n S b) ≤ rangeCount Q p0 := by
    by_cases hne : ∃ r, r < Q ∧ inCell n S b r = true
    · let d1 := stepD Q (i1.val + 1)
      rcases exists_min_in_range (fun r => r % d1) hne with ⟨r0, hr0_lt, hr0_in, hr0_min⟩
      have hr0_cell : ∀ i : Fin n, S i = true → qClass Q (i.val + 1) r0 = b i :=
        of_decide_eq_true hr0_in
      let φ : Nat → Nat := fun r => (r + Q - r0) % Q
      apply rangeCount_le_of_inj φ
      · intro r hr hrin
        have hr_cell : ∀ i : Fin n, S i = true → qClass Q (i.val + 1) r = b i :=
          of_decide_eq_true hrin
        refine ⟨Nat.mod_lt _ hQ, ?_⟩
        simp only [p0, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · apply (interCard_eq_zero_iff S _).mpr
          intro i hSi
          unfold torusSet
          have hsame : qClass Q (i.val + 1) r = qClass Q (i.val + 1) r0 := by
            rw [hr_cell i hSi, hr0_cell i hSi]
          have hsub := qClass_sub_mod_ne_one hQ
            (three_mul_dvd_torusQ (Nat.succ_pos i.val) i.isLt) hr hr0_lt hsame
          exact decide_eq_false (by change qClass Q (i.val + 1) (φ r) ≠ 1; rw [hsub]; split <;> decide)
        · have hsame1 : qClass Q (i1.val + 1) r = qClass Q (i1.val + 1) r0 := by
            rw [hr_cell i1 hi1, hr0_cell i1 hi1]
          have hsub1 := qClass_sub_mod_ne_one hQ
            (three_mul_dvd_torusQ (Nat.succ_pos i1.val) i1.isLt) hr hr0_lt hsame1
          have hge1 : r % d1 ≥ r0 % d1 := hr0_min r hr hrin
          change qClass Q (i1.val + 1) (φ r) = 0
          rw [hsub1]
          simp [d1] at hge1 ⊢
          omega
      · intro r1 r2 hr1 hr2 _ _ heq
        have hinv : ∀ r, r < Q → (φ r + r0) % Q = r := by
          intro r hr
          by_cases hge : r0 ≤ r
          · have : φ r = r - r0 := by
              show (r + Q - r0) % Q = r - r0
              have h1 : r + Q - r0 = (r - r0) + Q := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [this, Nat.sub_add_cancel hge, Nat.mod_eq_of_lt hr]
          · have : φ r = r + Q - r0 := Nat.mod_eq_of_lt (by omega)
            rw [this]
            have h1 : r + Q - r0 + r0 = r + Q := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        have h1 := hinv r1 hr1
        have h2 := hinv r2 hr2
        rw [heq] at h1
        omega
    · have hzero : rangeCount Q (inCell n S b) = 0 := by
        have haux : ∀ m (p : Nat → Bool), (∀ r, r < m → p r = false) → rangeCount m p = 0 := by
          intro m p hall
          induction m with
          | zero => rfl
          | succ k ih =>
            simp only [rangeCount, rangeSum]
            have h1 := ih (fun r hr => hall r (Nat.lt_succ_of_lt hr))
            unfold rangeCount at h1
            rw [h1, hall k (Nat.lt_succ_self k)]
            rfl
        apply haux
        intro r hr
        cases h : inCell n S b r with
        | false => rfl
        | true => exfalso; exact hne ⟨r, hr, h⟩
      rw [hzero]; exact Nat.zero_le _
  change 2 * rangeCount Q (inCell n S b) ≤ countN n S 0
  omega

/-- Corollary 3.3a: `2 * N_k(S) ≤ N_0(S)` for every nonempty `S` of size `k`. -/
theorem two_mul_Nk_le_N0 {n : Nat} (S : Subset n) (hpos : 0 < subCard S) :
    2 * countN n S (subCard S) ≤ countN n S 0 := by
  have hle : countN n S (subCard S) ≤ rangeCount (torusQ n) (inCell n S (fun _ => 1)) := by
    apply rangeCount_le_of_imp
    intro r _ hcard
    have heq : interCard S (torusSet n r) = subCard S := of_decide_eq_true hcard
    -- If `interCard S T = subCard S`, then `∀ i, S i = true → T i = true`
    have hall : ∀ i : Fin n, S i = true → torusSet n r i = true := by
      intro i hSi
      cases hTi : torusSet n r i with
      | true => rfl
      | false =>
        -- Strict inequality: `interCard S T < subCard S` because at index `i`, `S i = true` but `inter = false`
        exfalso
        have hstrict : ∀ m (p q : Nat → Bool),
            (∀ j, j < m → p j = true → q j = true) →
            (∃ j, j < m ∧ p j = false ∧ q j = true) →
            rangeCount m p < rangeCount m q := by
          intro m p q hle' hex
          induction m with
          | zero => rcases hex with ⟨j, hj, _⟩; omega
          | succ m' ih =>
            simp only [rangeCount, rangeSum]
            rcases hex with ⟨j, hj, hpj, hqj⟩
            by_cases hjm : j = m'
            · subst hjm
              have hprev : rangeCount j p ≤ rangeCount j q :=
                rangeCount_le_of_imp (fun x hx hx' => hle' x (Nat.lt_succ_of_lt hx) hx')
              unfold rangeCount at hprev
              simp [hpj, hqj]; omega
            · have hprev : rangeCount m' p < rangeCount m' q :=
                ih (fun x hx hx' => hle' x (Nat.lt_succ_of_lt hx) hx') ⟨j, by omega, hpj, hqj⟩
              have htop : (if p m' = true then 1 else 0) ≤ (if q m' = true then 1 else 0) := by
                cases hpk : p m' with
                | false => exact Nat.zero_le _
                | true => rw [hle' m' (Nat.lt_succ_self m') hpk]; exact Nat.le_refl 1
              unfold rangeCount at hprev
              omega
        have hlt : interCard S (torusSet n r) < subCard S := by
          apply hstrict n
          · intro j hj h
            simp only [hj, ↓reduceDIte, interSubset, Bool.and_eq_true] at h ⊢; exact h.1
          · exact ⟨i.val, i.isLt, by simp [i.isLt, interSubset, hSi, hTi], by simp [i.isLt, hSi]⟩
        omega
    exact decide_eq_true (fun i hSi => of_decide_eq_true (hall i hSi))
  have hcell := two_mul_cell_le_N0 S hpos (fun _ => 1)
  omega

/-- Corollary 3.3b: `N_{k-1}(S) ≤ k * N_0(S)` for every nonempty `S` of size `k`. -/
theorem Nk_sub_one_le_k_mul_N0 {n : Nat} (S : Subset n) (hpos : 0 < subCard S) :
    countN n S (subCard S - 1) ≤ subCard S * countN n S 0 := by
  let Q := torusQ n
  let bFor : Fin n → Nat → (Fin n → Nat) := fun u c i => if i = u then c else 1
  -- Every `r` with `interCard S T_r = subCard S - 1` lies in `inCell n S (bFor u c)` for some `u ∈ S`, `c ∈ {0, 2}`
  have hcover : ∀ r, r < Q → interCard S (torusSet n r) = subCard S - 1 →
      ∃ u : Fin n, S u = true ∧ (inCell n S (bFor u 0) r = true ∨ inCell n S (bFor u 2) r = true) := by
    intro r _ hcard
    -- There exists at least one `u ∈ S` with `T_r u = false` (else `interCard = subCard`)
    have hex : ∃ u : Fin n, S u = true ∧ torusSet n r u = false := by
      cases Classical.em (∃ u : Fin n, S u = true ∧ torusSet n r u = false) with
      | inl h => exact h
      | inr hnone =>
        exfalso
        have heq : interCard S (torusSet n r) = subCard S := by
          apply rangeCount_congr
          intro i hi
          simp only [hi, ↓reduceDIte, interSubset]
          cases hSi : S ⟨i, hi⟩ with
          | false => rfl
          | true =>
            cases hTi : torusSet n r ⟨i, hi⟩ with
            | true => rfl
            | false => exfalso; exact hnone ⟨⟨i, hi⟩, hSi, hTi⟩
        omega
    rcases hex with ⟨u, hSu, hTu⟩
    -- And for every other `v ∈ S` with `v ≠ u`, `T_r v = true` (else `interCard ≤ subCard - 2`)
    have huniq : ∀ v : Fin n, S v = true → v ≠ u → torusSet n r v = true := by
      intro v hSv hne
      cases hTv : torusSet n r v with
      | true => rfl
      | false =>
        exfalso
        -- Two distinct elements of `S` missing from `T_r` implies `interCard + 2 ≤ subCard`
        have hdrop2 : ∀ m (p q : Nat → Bool) (a b : Nat),
            (∀ j, j < m → p j = true → q j = true) →
            a < m → b < m → a ≠ b →
            p a = false → q a = true → p b = false → q b = true →
            rangeCount m p + 2 ≤ rangeCount m q := by
          intro m p q a b hle ha hb hab hpa hqa hpb hqb
          let q1 : Nat → Bool := fun j => q j && decide (j ≠ a)
          have h1 : rangeCount m q1 + 1 = rangeCount m q := rangeCount_clear_one ha hqa
          let q2 : Nat → Bool := fun j => q1 j && decide (j ≠ b)
          have hq1b : q1 b = true := by simp [q1, hqb, Ne.symm hab]
          have h2 : rangeCount m q2 + 1 = rangeCount m q1 := rangeCount_clear_one hb hq1b
          have hle2 : rangeCount m p ≤ rangeCount m q2 := by
            apply rangeCount_le_of_imp
            intro j hj hpj
            have hqj := hle j hj hpj
            have hja : j ≠ a := by intro h; subst h; rw [hpa] at hpj; cases hpj
            have hjb : j ≠ b := by intro h; subst h; rw [hpb] at hpj; cases hpj
            simp [q2, q1, hqj, hja, hjb]
          omega
        have h2 := hdrop2 n
          (fun j => if h : j < n then interSubset S (torusSet n r) ⟨j, h⟩ else false)
          (fun j => if h : j < n then S ⟨j, h⟩ else false)
          u.val v.val
          (fun j hj h => by simp only [hj, ↓reduceDIte, interSubset, Bool.and_eq_true] at h ⊢; exact h.1)
          u.isLt v.isLt (fun h => hne (Fin.ext h.symm))
          (by simp [u.isLt, interSubset, hSu, hTu]) (by simp [u.isLt, hSu])
          (by simp [v.isLt, interSubset, hSv, hTv]) (by simp [v.isLt, hSv])
        change interCard S (torusSet n r) + 2 ≤ subCard S at h2
        omega
    have hqu_ne1 : qClass Q (u.val + 1) r ≠ 1 := of_decide_eq_false hTu
    have hqu_lt3 : qClass Q (u.val + 1) r < 3 := Nat.mod_lt _ (by decide)
    have hqu_cases : qClass Q (u.val + 1) r = 0 ∨ qClass Q (u.val + 1) r = 2 := by omega
    refine ⟨u, hSu, ?_⟩
    rcases hqu_cases with h0 | h2
    · left
      apply decide_eq_true
      intro i hSi
      by_cases hiu : i = u
      · subst hiu; simp only [bFor, ↓reduceIte]; exact h0
      · simp only [bFor, hiu, ↓reduceIte]; exact of_decide_eq_true (huniq i hSi hiu)
    · right
      apply decide_eq_true
      intro i hSi
      by_cases hiu : i = u
      · subst hiu; simp only [bFor, ↓reduceIte]; exact h2
      · simp only [bFor, hiu, ↓reduceIte]; exact of_decide_eq_true (huniq i hSi hiu)
  -- Sum the cover inequality over `r < Q`, then swap sums
  have hpt : ∀ r, r < Q →
      (if decide (interCard S (torusSet n r) = subCard S - 1) = true then 1 else 0) ≤
      rangeSum n (fun i =>
        if h : i < n then
          if S ⟨i, h⟩ = true then
            (if inCell n S (bFor ⟨i, h⟩ 0) r = true then 1 else 0) +
            (if inCell n S (bFor ⟨i, h⟩ 2) r = true then 1 else 0)
          else 0
        else 0) := by
    intro r hr
    cases hcard : decide (interCard S (torusSet n r) = subCard S - 1) with
    | false => exact Nat.zero_le _
    | true =>
      rcases hcover r hr (of_decide_eq_true hcard) with ⟨u, hSu, hcell⟩
      have hge1 : ∀ m (f : Nat → Nat) (k : Nat), k < m → 1 ≤ f k → 1 ≤ rangeSum m f := by
        intro m f k hk hfk
        induction m with
        | zero => omega
        | succ m' ih =>
          simp only [rangeSum]
          by_cases hkm : k = m'
          · subst hkm; omega
          · have := ih (by omega); omega
      apply hge1 n _ u.val u.isLt
      simp only [u.isLt, ↓reduceDIte, hSu, ↓reduceIte]
      rcases hcell with hc0 | hc2
      · rw [hc0]; simp
      · rw [hc2]; simp
  have hsum : countN n S (subCard S - 1) ≤
      rangeSum n (fun i =>
        if h : i < n then
          if S ⟨i, h⟩ = true then
            rangeCount Q (inCell n S (bFor ⟨i, h⟩ 0)) +
            rangeCount Q (inCell n S (bFor ⟨i, h⟩ 2))
          else 0
        else 0) := by
    have h1 := rangeSum_le_rangeSum hpt
    rw [rangeSum_swap] at h1
    refine Nat.le_trans h1 (Nat.le_of_eq ?_)
    apply rangeSum_congr
    intro i hi
    simp only [hi, ↓reduceDIte]
    cases hSi : S ⟨i, hi⟩ with
    | false => simp [rangeSum_const]
    | true => simp only [↓reduceIte]; exact rangeSum_add Q _ _
  have hbound : 2 * countN n S (subCard S - 1) ≤ 2 * (subCard S * countN n S 0) := by
    have h2 : 2 * rangeSum n (fun i =>
        if h : i < n then
          if S ⟨i, h⟩ = true then
            rangeCount Q (inCell n S (bFor ⟨i, h⟩ 0)) +
            rangeCount Q (inCell n S (bFor ⟨i, h⟩ 2))
          else 0
        else 0) ≤
        rangeSum n (fun i =>
          (if (if h : i < n then S ⟨i, h⟩ else false) = true then 1 else 0) * (2 * countN n S 0)) := by
      rw [← rangeSum_mul_left]
      apply rangeSum_le_rangeSum
      intro i hi
      simp only [hi, ↓reduceDIte]
      cases hSi : S ⟨i, hi⟩ with
      | false => simp
      | true =>
        simp only [↓reduceIte, Nat.one_mul]
        have c0 := two_mul_cell_le_N0 S hpos (bFor ⟨i, hi⟩ 0)
        have c2 := two_mul_cell_le_N0 S hpos (bFor ⟨i, hi⟩ 2)
        change 2 * (rangeCount (torusQ n) (inCell n S (bFor ⟨i, hi⟩ 0)) +
                    rangeCount (torusQ n) (inCell n S (bFor ⟨i, hi⟩ 2))) ≤ _
        omega
    have hmul : ∀ m (f : Nat → Nat) (c : Nat), rangeSum m (fun i => f i * c) = rangeSum m f * c := by
      intro m f c
      induction m with
      | zero => simp [rangeSum]
      | succ k ih => simp only [rangeSum, ih, Nat.add_mul]
    rw [hmul] at h2
    change 2 * _ ≤ subCard S * (2 * countN n S 0) at h2
    have : subCard S * (2 * countN n S 0) = 2 * (subCard S * countN n S 0) := by ac_rfl
    omega
  omega

/-- Extract the sorted list of elements of `S : Subset n`. -/
def elementsOf : {n : Nat} → Subset n → List (Fin n)
  | 0, _ => []
  | n + 1, S =>
    let rest := (elementsOf (fun i : Fin n => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).map
      (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    if S ⟨n, Nat.lt_succ_self n⟩ then rest ++ [⟨n, Nat.lt_succ_self n⟩] else rest

theorem elementsOf_length {n : Nat} (S : Subset n) : (elementsOf S).length = subCard S := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold elementsOf subCard rangeCount
    simp only [rangeSum]
    have hprev : rangeSum k (fun i => if (if h : i < k + 1 then S ⟨i, h⟩ else false) = true then 1 else 0) =
                 subCard (fun i : Fin k => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
      unfold subCard rangeCount
      apply rangeSum_congr
      intro i hi
      simp [hi, Nat.lt_succ_of_lt hi]
    rw [hprev, ← ih (fun i : Fin k => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    cases hSk : S ⟨k, Nat.lt_succ_self k⟩ <;> simp [Nat.lt_succ_self k, hSk]

theorem mem_elementsOf_iff {n : Nat} (S : Subset n) (i : Fin n) :
    i ∈ elementsOf S ↔ S i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | succ k ih =>
    unfold elementsOf
    by_cases hik : i.val = k
    · have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
      subst hi_eq
      cases hSk : S ⟨k, Nat.lt_succ_self k⟩ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map, iff_false, not_exists, not_and]
        intro x _ heq
        have hv : x.val = k := congrArg Fin.val heq
        have := x.isLt
        omega
      | true => simp
    · have hlt : i.val < k := by omega
      have hih := ih (fun j : Fin k => S ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, hlt⟩
      cases hSk : S ⟨k, Nat.lt_succ_self k⟩ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map]
        constructor
        · rintro ⟨x, hx, heq⟩
          have hxv : x = ⟨i.val, hlt⟩ := Fin.ext (show x.val = i.val from congrArg Fin.val heq)
          subst hxv; exact hih.mp hx
        · intro hSi
          exact ⟨⟨i.val, hlt⟩, hih.mpr hSi, Fin.ext rfl⟩
      | true =>
        simp only [↓reduceIte, List.mem_append, List.mem_map, List.mem_singleton]
        constructor
        · rintro (⟨x, hx, heq⟩ | heq)
          · have hxv : x = ⟨i.val, hlt⟩ := Fin.ext (show x.val = i.val from congrArg Fin.val heq)
            subst hxv; exact hih.mp hx
          · exfalso; have hv : i.val = k := congrArg Fin.val heq; omega
        · intro hSi
          left; exact ⟨⟨i.val, hlt⟩, hih.mpr hSi, Fin.ext rfl⟩

/-- `elementsOf S` is strictly increasing in `.val`. -/
def IsStrictlyInc {n : Nat} : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.val < b.val ∧ IsStrictlyInc (b :: rest)

theorem elementsOf_strictlyInc {n : Nat} (S : Subset n) :
    ∀ x y, ∀ l1 l2 l3, elementsOf S = l1 ++ [x] ++ l2 ++ [y] ++ l3 → x.val < y.val := by
  induction n with
  | zero =>
    intro x y l1 l2 l3 h
    simp [elementsOf] at h
  | succ k ih =>
    intro x y l1 l2 l3 h
    unfold elementsOf at h
    let S' : Subset k := fun i => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hmap_lt : ∀ z, z ∈ (elementsOf S').map (fun i : Fin k => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1))) → z.val < k := by
      intro z hz
      rw [List.mem_map] at hz
      rcases hz with ⟨w, _, rfl⟩
      exact w.isLt
    cases hSk : S ⟨k, Nat.lt_succ_self k⟩ with
    | false =>
      simp only [hSk, Bool.false_eq_true, ↓reduceIte] at h
      -- Pull back list decomposition across `List.map`
      have hlen_x : x.val < k := hmap_lt x (by rw [h]; simp)
      have hlen_y : y.val < k := hmap_lt y (by rw [h]; simp)
      have hpull : ∀ (l : List (Fin k)) (a b : List (Fin (k + 1))),
          l.map (fun i : Fin k => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1))) = a ++ b →
          ∃ la lb, l = la ++ lb ∧
            la.map (fun i : Fin k => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1))) = a ∧
            lb.map (fun i : Fin k => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1))) = b := by
        intro l a b heq
        refine ⟨l.take a.length, l.drop a.length, (List.take_append_drop a.length l).symm, ?_, ?_⟩
        · rw [List.map_take, heq, List.take_left' (by rfl)]
        · rw [List.map_drop, heq, List.drop_left' (by rfl)]
      rcases hpull (elementsOf S') l1 ([x] ++ l2 ++ [y] ++ l3) (by simpa [List.append_assoc] using h) with ⟨a1, r1, hr1, _, hr1m⟩
      rcases hpull r1 [x] (l2 ++ [y] ++ l3) (by simpa [List.append_assoc] using hr1m) with ⟨ax, r2, hr2, haxm, hr2m⟩
      rcases hpull r2 l2 ([y] ++ l3) (by simpa [List.append_assoc] using hr2m) with ⟨a2, r3, hr3, _, hr3m⟩
      rcases hpull r3 [y] l3 (by simpa [List.append_assoc] using hr3m) with ⟨ay, a3, hr4, haym, _⟩
      cases ax with
      | nil => simp at haxm
      | cons x' ax' =>
        cases ax' with
        | cons _ _ => simp at haxm
        | nil =>
          cases ay with
          | nil => simp at haym
          | cons y' ay' =>
            cases ay' with
            | cons _ _ => simp at haym
            | nil =>
              simp at haxm haym
              have hx' : x'.val = x.val := congrArg Fin.val haxm
              have hy' : y'.val = y.val := congrArg Fin.val haym
              have hlt := ih S' x' y' a1 a2 a3 (by rw [hr1, hr2, hr3, hr4]; simp [List.append_assoc])
              omega
    | true =>
      simp only [hSk, ↓reduceIte] at h
      -- Either `y` is the trailing element `⟨k, _⟩` (and `x` is in `rest`, so `x.val < k = y.val`),
      -- or both `x` and `y` lie in `rest` (reduce to `ih`).
      cases l3 with
      | nil =>
        -- `y` is the last element of `rest ++ [⟨k, _⟩]`, so `y = ⟨k, _⟩` and `x ∈ rest`
        have hlast : (l1 ++ [x] ++ l2 ++ [y]).getLast? = some y := List.getLast?_concat
        have hlast2 : ((elementsOf S').map (fun i : Fin k => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1))) ++ [(⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))]).getLast? = some (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) := List.getLast?_concat
        rw [List.append_nil] at h
        rw [h] at hlast2
        rw [hlast] at hlast2
        have hy : y = ⟨k, Nat.lt_succ_self k⟩ := Option.some.inj hlast2
        have hdrop : (elementsOf S').map (fun i : Fin k => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1))) = l1 ++ [x] ++ l2 := by
          have := congrArg List.dropLast h
          rw [List.dropLast_concat, List.dropLast_concat] at this
          exact this
        have hxlt : x.val < k := hmap_lt x (by rw [hdrop]; simp)
        rw [hy]; exact hxlt
      | cons z zs =>
        -- `l3` is nonempty, so dropping the last element keeps `l1 ++ [x] ++ l2 ++ [y] ++ (z :: zs).dropLast`
        have hdrop : (elementsOf S').map (fun i : Fin k => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1))) =
            l1 ++ [x] ++ l2 ++ [y] ++ (z :: zs).dropLast := by
          have h1 := congrArg List.dropLast h
          rw [List.dropLast_concat] at h1
          have hne : z :: zs ≠ [] := List.cons_ne_nil z zs
          have h2 : (l1 ++ [x] ++ l2 ++ [y] ++ (z :: zs)).dropLast =
              l1 ++ [x] ++ l2 ++ [y] ++ (z :: zs).dropLast := by
            rw [List.dropLast_append_of_ne_nil hne]
          rw [h2] at h1
          exact h1
        have hpull : ∀ (l : List (Fin k)) (a b : List (Fin (k + 1))),
            l.map (fun i : Fin k => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1))) = a ++ b →
            ∃ la lb, l = la ++ lb ∧
              la.map (fun i : Fin k => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1))) = a ∧
              lb.map (fun i : Fin k => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (k + 1))) = b := by
          intro l a b heq
          refine ⟨l.take a.length, l.drop a.length, (List.take_append_drop a.length l).symm, ?_, ?_⟩
          · rw [List.map_take, heq, List.take_left' (by rfl)]
          · rw [List.map_drop, heq, List.drop_left' (by rfl)]
        rcases hpull (elementsOf S') l1 ([x] ++ l2 ++ [y] ++ (z :: zs).dropLast) (by simpa [List.append_assoc] using hdrop) with ⟨a1, r1, hr1, _, hr1m⟩
        rcases hpull r1 [x] (l2 ++ [y] ++ (z :: zs).dropLast) (by simpa [List.append_assoc] using hr1m) with ⟨ax, r2, hr2, haxm, hr2m⟩
        rcases hpull r2 l2 ([y] ++ (z :: zs).dropLast) (by simpa [List.append_assoc] using hr2m) with ⟨a2, r3, hr3, _, hr3m⟩
        rcases hpull r3 [y] (z :: zs).dropLast (by simpa [List.append_assoc] using hr3m) with ⟨ay, a3, hr4, haym, _⟩
        cases ax with
        | nil => simp at haxm
        | cons x' ax' =>
          cases ax' with
          | cons _ _ => simp at haxm
          | nil =>
            cases ay with
            | nil => simp at haym
            | cons y' ay' =>
              cases ay' with
              | cons _ _ => simp at haym
              | nil =>
                simp at haxm haym
                have hx' : x'.val = x.val := congrArg Fin.val haxm
                have hy' : y'.val = y.val := congrArg Fin.val haym
                have hlt := ih S' x' y' a1 a2 a3 (by rw [hr1, hr2, hr3, hr4]; simp [List.append_assoc])
                omega

/-- Corollary 3.3c (`k = 4`): `N_1(S) ≤ 16 * N_0(S)` whenever `subCard S = 4`. -/
theorem N1_le_16_mul_N0_of_card_four {n : Nat} (S : Subset n) (h4 : subCard S = 4) :
    countN n S 1 ≤ 16 * countN n S 0 := by
  have hlen : (elementsOf S).length = 4 := by rw [elementsOf_length, h4]
  match hel : elementsOf S with
  | [x0, x1, x2, x3] =>
    have hmem : ∀ i : Fin n, S i = true ↔ i = x0 ∨ i = x1 ∨ i = x2 ∨ i = x3 := by
      intro i
      rw [← mem_elementsOf_iff, hel]
      simp
    have h01 : x0.val < x1.val := elementsOf_strictlyInc S x0 x1 [] [] [x2, x3] (by simp [hel])
    have h12 : x1.val < x2.val := elementsOf_strictlyInc S x1 x2 [x0] [] [x3] (by simp [hel])
    have h23 : x2.val < x3.val := elementsOf_strictlyInc S x2 x3 [x0, x1] [] [] (by simp [hel])
    have hne01 : x0 ≠ x1 := fun h => by subst h; omega
    have hne02 : x0 ≠ x2 := fun h => by subst h; omega
    have hne03 : x0 ≠ x3 := fun h => by subst h; omega
    have hne12 : x1 ≠ x2 := fun h => by subst h; omega
    have hne13 : x1 ≠ x3 := fun h => by subst h; omega
    have hne23 : x2 ≠ x3 := fun h => by subst h; omega
    -- Encode all 81 base-3 tuples `(b0, b1, b2, b3)` via `idx = b0 + 3*b1 + 9*b2 + 27*b3 < 81`.
    -- Exactly 32 of them have count of 1's equal to 1.
    let ones4 (idx : Nat) : Nat :=
      (if idx % 3 = 1 then 1 else 0) +
      (if (idx / 3) % 3 = 1 then 1 else 0) +
      (if (idx / 9) % 3 = 1 then 1 else 0) +
      (if (idx / 27) % 3 = 1 then 1 else 0)
    let cellB (idx : Nat) : Fin n → Nat := fun i =>
      if i = x0 then idx % 3
      else if i = x1 then (idx / 3) % 3
      else if i = x2 then (idx / 9) % 3
      else if i = x3 then (idx / 27) % 3
      else 0
    have hcount32 : rangeSum 81 (fun idx => if ones4 idx = 1 then 1 else 0) = 32 := by decide
    have hcover : ∀ r, interCard S (torusSet n r) = 1 →
        ∃ idx, idx < 81 ∧ ones4 idx = 1 ∧ inCell n S (cellB idx) r = true := by
      intro r hcard
      have hqlt : ∀ x : Fin n, qClass (torusQ n) (x.val + 1) r < 3 :=
        fun x => Nat.mod_lt _ (by decide)
      let q0 := qClass (torusQ n) (x0.val + 1) r
      let q1 := qClass (torusQ n) (x1.val + 1) r
      let q2 := qClass (torusQ n) (x2.val + 1) r
      let q3 := qClass (torusQ n) (x3.val + 1) r
      have hsum4 : interCard S (torusSet n r) =
          (if q0 = 1 then 1 else 0) + (if q1 = 1 then 1 else 0) +
          (if q2 = 1 then 1 else 0) + (if q3 = 1 then 1 else 0) := by
        have hstep : ∀ (a b c d : Nat), a < n → b < n → c < n → d < n →
            a < b → b < c → c < d → ∀ (f : Nat → Nat),
            (∀ j, j < n → j ≠ a → j ≠ b → j ≠ c → j ≠ d → f j = 0) →
            rangeSum n f = f a + f b + f c + f d := by
          intro a b c d ha hb hc hd hab hbc hcd f hz
          have h1 : ∀ m, m ≤ n → rangeSum m f =
              (if a < m then f a else 0) + (if b < m then f b else 0) +
              (if c < m then f c else 0) + (if d < m then f d else 0) := by
            intro m hm
            induction m with
            | zero => simp [rangeSum]
            | succ k ih =>
              simp only [rangeSum, ih (by omega)]
              by_cases hka : k = a
              · subst hka
                have hb' : ¬(b < k) := by omega
                have hb'' : ¬(b < k + 1) := by omega
                have hc' : ¬(c < k) := by omega
                have hc'' : ¬(c < k + 1) := by omega
                have hd' : ¬(d < k) := by omega
                have hd'' : ¬(d < k + 1) := by omega
                simp [hb', hb'', hc', hc'', hd', hd'']
              · by_cases hkb : k = b
                · subst hkb
                  have ha' : a < k := by omega
                  have ha'' : a < k + 1 := by omega
                  have hc' : ¬(c < k) := by omega
                  have hc'' : ¬(c < k + 1) := by omega
                  have hd' : ¬(d < k) := by omega
                  have hd'' : ¬(d < k + 1) := by omega
                  simp [ha', ha'', hc', hc'', hd', hd'']
                · by_cases hkc : k = c
                  · subst hkc
                    have ha' : a < k := by omega
                    have ha'' : a < k + 1 := by omega
                    have hb' : b < k := by omega
                    have hb'' : b < k + 1 := by omega
                    have hd' : ¬(d < k) := by omega
                    have hd'' : ¬(d < k + 1) := by omega
                    simp [ha', ha'', hb', hb'', hd', hd'']
                  · by_cases hkd : k = d
                    · subst hkd
                      have ha' : a < k := by omega
                      have ha'' : a < k + 1 := by omega
                      have hb' : b < k := by omega
                      have hb'' : b < k + 1 := by omega
                      have hc' : c < k := by omega
                      have hc'' : c < k + 1 := by omega
                      simp [ha', ha'', hb', hb'', hc', hc'']
                    · rw [hz k (by omega) hka hkb hkc hkd]
                      have ha' : (a < k + 1) ↔ (a < k) := by omega
                      have hb' : (b < k + 1) ↔ (b < k) := by omega
                      have hc' : (c < k + 1) ↔ (c < k) := by omega
                      have hd' : (d < k + 1) ↔ (d < k) := by omega
                      simp [ha', hb', hc', hd']
          have := h1 n (Nat.le_refl n)
          simp [ha, hb, hc, hd] at this
          exact this
        unfold interCard subCard rangeCount
        rw [hstep x0.val x1.val x2.val x3.val x0.isLt x1.isLt x2.isLt x3.isLt h01 h12 h23]
        · have hS0 : S x0 = true := (hmem x0).mpr (Or.inl rfl)
          have hS1 : S x1 = true := (hmem x1).mpr (Or.inr (Or.inl rfl))
          have hS2 : S x2 = true := (hmem x2).mpr (Or.inr (Or.inr (Or.inl rfl)))
          have hS3 : S x3 = true := (hmem x3).mpr (Or.inr (Or.inr (Or.inr rfl)))
          simp [x0.isLt, x1.isLt, x2.isLt, x3.isLt, interSubset, torusSet, hS0, hS1, hS2, hS3, q0, q1, q2, q3]
        · intro j hj hj0 hj1 hj2 hj3
          have hSf : S ⟨j, hj⟩ = false := by
            cases hS : S ⟨j, hj⟩ with
            | false => rfl
            | true =>
              exfalso
              rcases (hmem ⟨j, hj⟩).mp hS with h | h | h | h
              · exact hj0 (congrArg Fin.val h)
              · exact hj1 (congrArg Fin.val h)
              · exact hj2 (congrArg Fin.val h)
              · exact hj3 (congrArg Fin.val h)
          simp [hj, interSubset, hSf]
      have hq0 := hqlt x0; have hq1 := hqlt x1; have hq2 := hqlt x2; have hq3 := hqlt x3
      let idx := q0 + 3 * q1 + 9 * q2 + 27 * q3
      have hidx_lt : idx < 81 := by omega
      have hd0 : idx % 3 = q0 := by omega
      have hd1 : (idx / 3) % 3 = q1 := by omega
      have hd2 : (idx / 9) % 3 = q2 := by omega
      have hd3 : (idx / 27) % 3 = q3 := by omega
      refine ⟨idx, hidx_lt, ?_, ?_⟩
      · dsimp [ones4]; rw [hd0, hd1, hd2, hd3]; omega
      · apply decide_eq_true
        intro i hSi
        rcases (hmem i).mp hSi with rfl | rfl | rfl | rfl
        · simp [cellB, hd0, q0]
        · simp [cellB, hne01.symm, hd1, q1]
        · simp [cellB, hne02.symm, hne12.symm, hd2, q2]
        · simp [cellB, hne03.symm, hne13.symm, hne23.symm, hd3, q3]
    have hpt : ∀ r, r < torusQ n →
        (if decide (interCard S (torusSet n r) = 1) = true then 1 else 0) ≤
        rangeSum 81 (fun idx => if ones4 idx = 1 then (if inCell n S (cellB idx) r = true then 1 else 0) else 0) := by
      intro r _
      cases h1 : decide (interCard S (torusSet n r) = 1) with
      | false => exact Nat.zero_le _
      | true =>
        rcases hcover r (of_decide_eq_true h1) with ⟨idx, hidx, hones, hcell⟩
        have hge1 : ∀ m (f : Nat → Nat) (k : Nat), k < m → 1 ≤ f k → 1 ≤ rangeSum m f := by
          intro m f k hk hfk
          induction m with
          | zero => omega
          | succ m' ih =>
            simp only [rangeSum]
            by_cases hkm : k = m'
            · subst hkm; omega
            · have := ih (by omega); omega
        exact hge1 81 _ idx hidx (by simp [hones, hcell])
    have hsum := rangeSum_le_rangeSum hpt
    rw [rangeSum_swap] at hsum
    have h2 : 2 * countN n S 1 ≤ 32 * countN n S 0 := by
      have hpos : 0 < subCard S := by omega
      have h3 : 2 * rangeSum 81 (fun idx =>
          rangeSum (torusQ n) (fun r => if ones4 idx = 1 then (if inCell n S (cellB idx) r = true then 1 else 0) else 0)) ≤
          rangeSum 81 (fun idx => (if ones4 idx = 1 then 1 else 0) * countN n S 0) := by
        rw [← rangeSum_mul_left]
        apply rangeSum_le_rangeSum
        intro idx _
        by_cases h1 : ones4 idx = 1
        · simp only [h1, ↓reduceIte, Nat.one_mul]
          exact two_mul_cell_le_N0 S hpos (cellB idx)
        · simp only [h1, ↓reduceIte, Nat.zero_mul]
          rw [rangeSum_const, Nat.mul_zero, Nat.mul_zero]
          exact Nat.le_refl 0
      have hmul : ∀ m (f : Nat → Nat) (c : Nat), rangeSum m (fun i => f i * c) = rangeSum m f * c := by
        intro m f c
        induction m with
        | zero => simp [rangeSum]
        | succ k ih => simp only [rangeSum, ih, Nat.add_mul]
      rw [hmul, hcount32] at h3
      change countN n S 1 ≤ _ at hsum
      omega
    omega
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hel] at hlen; simp at hlen

/-! ## Section 3: Elementary Bijection Proof of Shakan's Pairwise Formula -/

/-- Mod-3 Dirichlet character `χ(m) ∈ {0, 1, -1}`. -/
def chi3 (m : Nat) : Int :=
  if m % 3 = 0 then 0 else if m % 3 = 1 then 1 else -1

/-- Pairwise torus count `N_{xy} = #{r < Q : q_x(r) = 1 ∧ q_y(r) = 1}`. -/
def pairCount (n x y : Nat) : Nat :=
  rangeCount (torusQ n) (fun r =>
    decide (qClass (torusQ n) x r = 1) && decide (qClass (torusQ n) y r = 1))

/-- Reduced coprime pairwise count `C(a, b) = #{v < 3ab : (v/b)%3 = 1 ∧ (v/a)%3 = 1}`. -/
def shakanC (a b : Nat) : Nat :=
  rangeCount (3 * a * b) (fun v => decide ((v / b) % 3 = 1) && decide ((v / a) % 3 = 1))

/-- Pure-`Init` Euclid's lemma via `Nat.gcd_mul_right`. -/
theorem dvd_of_gcd_one_dvd_mul {a b d : Nat} (hg : Nat.gcd a b = 1) (hdvd : a ∣ b * d) : a ∣ d := by
  have h1 : a ∣ Nat.gcd (a * d) (b * d) := Nat.dvd_gcd (Nat.dvd_mul_right a d) hdvd
  rw [Nat.gcd_mul_right, hg, Nat.one_mul] at h1
  exact h1

/-- Pure-`Init` coprimality after dividing by `gcd`. -/
theorem gcd_div_gcd_eq_one {x y : Nat} (hx : 0 < x) :
    Nat.gcd (x / Nat.gcd x y) (y / Nat.gcd x y) = 1 := by
  let g := Nat.gcd x y
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
  let d := Nat.gcd (x / g) (y / g)
  have hdx : g * d ∣ x := by
    rcases Nat.gcd_dvd_left (x / g) (y / g) with ⟨k, hk⟩
    exact ⟨k, by
      have hgx : g * (x / g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
      calc x = g * (x / g) := hgx.symm
      _ = g * (d * k) := by rw [hk]
      _ = g * d * k := by ac_rfl⟩
  have hdy : g * d ∣ y := by
    rcases Nat.gcd_dvd_right (x / g) (y / g) with ⟨k, hk⟩
    exact ⟨k, by
      have hgy : g * (y / g) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
      calc y = g * (y / g) := hgy.symm
      _ = g * (d * k) := by rw [hk]
      _ = g * d * k := by ac_rfl⟩
  have hgd : g * d ∣ g := Nat.dvd_gcd hdx hdy
  have hd_pos : 0 < d := by
    have hxg : 0 < x / g := by
      have hgx : g * (x / g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
      by_cases h0 : x / g = 0
      · rw [h0, Nat.mul_zero] at hgx; omega
      · exact Nat.pos_of_ne_zero h0
    exact Nat.gcd_pos_of_pos_left _ hxg
  have hle : g * d ≤ g := Nat.le_of_dvd hg_pos hgd
  have : d ≤ 1 := by
    by_cases hgt : 2 ≤ d
    · have : g * 2 ≤ g * d := Nat.mul_le_mul_left g hgt
      omega
    · omega
  exact Nat.le_antisymm this hd_pos

/-- Pure-`Init` `lcm` divisibility: if `g = gcd x y`, `x ∣ M`, `y ∣ M`, then `(x / g) * (y / g) * g ∣ M`. -/
theorem lcm_dvd_of_dvd {x y M : Nat} (hx : 0 < x) (hxM : x ∣ M) (hyM : y ∣ M) :
    (x / Nat.gcd x y) * (y / Nat.gcd x y) * Nat.gcd x y ∣ M := by
  let g := Nat.gcd x y
  let a := x / g
  let b := y / g
  have hgx : g * a = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hgy : g * b = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have hcop : Nat.gcd a b = 1 := gcd_div_gcd_eq_one hx
  rcases hxM with ⟨k1, hk1⟩
  rcases hyM with ⟨k2, hk2⟩
  have hba : b ∣ a * k1 := by
    have h1 : g * (a * k1) = g * (b * k2) := by
      calc g * (a * k1) = (g * a) * k1 := by ac_rfl
      _ = x * k1 := by rw [hgx]
      _ = M := hk1.symm
      _ = y * k2 := hk2
      _ = (g * b) * k2 := by rw [hgy]
      _ = g * (b * k2) := by ac_rfl
    have h2 : a * k1 = b * k2 := Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left y hx) h1
    exact ⟨k2, h2⟩
  have hbk1 : b ∣ k1 := dvd_of_gcd_one_dvd_mul (by rw [Nat.gcd_comm]; exact hcop) hba
  rcases hbk1 with ⟨m, hm⟩
  exact ⟨m, by
    calc M = x * k1 := hk1
    _ = (g * a) * (b * m) := by rw [hgx, hm]
    _ = a * b * g * m := by ac_rfl⟩

/-- Symmetry `shakanC a b = shakanC b a`. -/
theorem shakanC_comm (a b : Nat) : shakanC a b = shakanC b a := by
  unfold shakanC
  have hlen : 3 * a * b = 3 * b * a := by ac_rfl
  rw [hlen]
  apply rangeCount_congr
  intro v _
  exact Bool.and_comm _ _

/-- Pigeonhole on `rangeCount`: an injection `φ : [0, m) → [0, m)` preserves `rangeCount` of any `P`. -/
theorem rangeCount_comp_eq_of_inj {m : Nat} (φ : Nat → Nat) (P : Nat → Bool)
    (hmem : ∀ k, k < m → φ k < m)
    (hinj : ∀ k1 k2, k1 < m → k2 < m → φ k1 = φ k2 → k1 = k2) :
    rangeCount m (fun k => P (φ k)) = rangeCount m P := by
  have hle1 : rangeCount m (fun k => P (φ k)) ≤ rangeCount m P :=
    rangeCount_le_of_inj φ (fun k hk h => ⟨hmem k hk, h⟩) (fun k1 k2 h1 h2 _ _ heq => hinj k1 k2 h1 h2 heq)
  have hle2 : rangeCount m (fun k => !(P (φ k))) ≤ rangeCount m (fun u => !(P u)) :=
    rangeCount_le_of_inj φ (fun k hk h => ⟨hmem k hk, h⟩) (fun k1 k2 h1 h2 _ _ heq => hinj k1 k2 h1 h2 heq)
  have hsum : ∀ (q : Nat → Bool), rangeCount m q + rangeCount m (fun u => !(q u)) = m := by
    intro q
    unfold rangeCount
    rw [← rangeSum_add]
    have hc : rangeSum m (fun i => (if q i = true then 1 else 0) + (if (fun u => !q u) i = true then 1 else 0)) =
        rangeSum m (fun _ => 1) := by
      apply rangeSum_congr
      intro i _
      dsimp only
      by_cases hq : q i = true <;> simp [hq]
    rw [hc, rangeSum_const, Nat.mul_one]
  have hs1 := hsum (fun k => P (φ k))
  have hs2 := hsum P
  omega

/-- Counting integers in an interval `[lo, hi)` inside `[0, m)`. -/
theorem rangeCount_interval (m lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ m) :
    rangeCount m (fun j => decide (lo ≤ j ∧ j < hi)) = hi - lo := by
  induction m generalizing hi with
  | zero =>
    have h1 : lo = 0 := by omega
    have h2 : hi = 0 := by omega
    simp [rangeCount, rangeSum, h1, h2]
  | succ k ih =>
    unfold rangeCount
    simp only [rangeSum]
    by_cases hlt : hi ≤ k
    · have h1 := ih hi hlo hlt
      unfold rangeCount at h1
      have hfalse : decide (lo ≤ k ∧ k < hi) = false := decide_eq_false (by omega)
      rw [h1]; simp [hfalse]
    · have heq : hi = k + 1 := by omega
      subst heq
      by_cases hlok : lo ≤ k
      · have hprev := ih k hlok (Nat.le_refl k)
        unfold rangeCount at hprev
        dsimp only at hprev
        have hcongr : rangeSum k (fun j => if decide (lo ≤ j ∧ j < k + 1) = true then 1 else 0) =
            rangeSum k (fun j => if decide (lo ≤ j ∧ j < k) = true then 1 else 0) := by
          apply rangeSum_congr
          intro j hj
          have : (lo ≤ j ∧ j < k + 1) ↔ (lo ≤ j ∧ j < k) := by omega
          simp [this]
        rw [hcongr, hprev]
        have h1 : (if decide (lo ≤ k ∧ k < k + 1) = true then 1 else 0) = 1 := by simp [hlok]
        rw [h1]; omega
      · have hloeq : lo = k + 1 := by omega
        subst hloeq
        have hzero : rangeSum k (fun j => if decide (k + 1 ≤ j ∧ j < k + 1) = true then 1 else 0) = 0 := by
          have : rangeSum k (fun j => if decide (k + 1 ≤ j ∧ j < k + 1) = true then 1 else 0) =
              rangeSum k (fun _ => 0) := by
            apply rangeSum_congr; intro j hj; simp [show ¬(k + 1 ≤ j ∧ j < k + 1) by omega]
          rw [this, rangeSum_const, Nat.mul_zero]
        rw [hzero]; simp

/-- Helper: `3 * shakanC a b = a * b` when `3 ∣ a` and `3 ∤ b`. -/
theorem three_mul_shakanC_of_dvd_three {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (h3a : a % 3 = 0) (h3b : b % 3 ≠ 0) :
    3 * shakanC a b = a * b := by
  let M := 3 * a * b
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos (by decide) ha) hb
  let q3 := a / 3
  have ha_eq : a = 3 * q3 := by omega
  let step := a * b
  have hstep_lt : step < M := by
    have h1 : 1 * (a * b) < 3 * (a * b) := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos ha hb)
    have h2 : M = 3 * (a * b) := by dsimp [M]; ac_rfl
    omega
  have hshift_b : ∀ v, (((v + step) % M) / b) % 3 = (v / b) % 3 := by
    intro v
    have hM_eq : M = b * (3 * a) := by dsimp [M]; ac_rfl
    have hstep_eq : step = (3 * q3) * b := by dsimp [step]; rw [ha_eq]
    have h1 : (v + step) % M / b = ((v + step) / b) % (3 * a) := by
      have hdiv := Nat.div_add_mod (v + step) M
      have hm1 : (v + step) / M * (3 * a) + ((v + step) % M) / b = (v + step) / b := by
        have hrew : v + step = (v + step) % M + ((v + step) / M * (3 * a)) * b := by
          have hmul : ((v + step) / M * (3 * a)) * b = M * ((v + step) / M) := by rw [hM_eq]; ac_rfl
          rw [hmul, Nat.add_comm ((v + step) % M)]; exact hdiv.symm
        conv => rhs; rw [hrew]
        rw [Nat.add_mul_div_right _ _ hb, Nat.add_comm]
      have hlt : ((v + step) % M) / b < 3 * a :=
        Nat.div_lt_of_lt_mul (by rw [← hM_eq]; exact Nat.mod_lt _ hM_pos)
      rw [← hm1, Nat.mul_comm ((v + step) / M) (3 * a), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [h1, Nat.mod_mod_of_dvd _ ⟨a, rfl⟩, hstep_eq, Nat.add_mul_div_right _ _ hb]
    omega
  have hshift_a : ∀ v, (((v + step) % M) / a) % 3 = ((v / a) % 3 + b % 3) % 3 := by
    intro v
    have hstep_eq : step = b * a := Nat.mul_comm a b
    have hM_eq : M = a * (3 * b) := by dsimp [M]; ac_rfl
    have hdiv := Nat.div_add_mod (v + step) M
    have hm1 : (v + step) / M * (3 * b) + ((v + step) % M) / a = (v + step) / a := by
      have hrew : v + step = (v + step) % M + ((v + step) / M * (3 * b)) * a := by
        have hmul : ((v + step) / M * (3 * b)) * a = M * ((v + step) / M) := by rw [hM_eq]; ac_rfl
        rw [hmul, Nat.add_comm ((v + step) % M)]; exact hdiv.symm
      conv => rhs; rw [hrew]
      rw [Nat.add_mul_div_right _ _ ha, Nat.add_comm]
    have hlt : ((v + step) % M) / a < 3 * b :=
      Nat.div_lt_of_lt_mul (by rw [← hM_eq]; exact Nat.mod_lt _ hM_pos)
    have h1 : (v + step) % M / a = ((v + step) / a) % (3 * b) := by
      rw [← hm1, Nat.mul_comm ((v + step) / M) (3 * b), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [h1, Nat.mod_mod_of_dvd _ ⟨b, rfl⟩, hstep_eq, Nat.add_mul_div_right _ _ ha]
    omega
  let cnt : Nat → Nat := fun c =>
    rangeCount M (fun v => decide ((v / b) % 3 = 1) && decide ((v / a) % 3 = c))
  have hrot : ∀ c, c < 3 → cnt c = cnt ((c + b % 3) % 3) := by
    intro c hc
    have hinj : ∀ v1 v2, v1 < M → v2 < M → (v1 + step) % M = (v2 + step) % M → v1 = v2 := by
      intro v1 v2 h1 h2 heq
      have hinv : ∀ v, v < M → ((v + step) % M + M - step) % M = v := by
        intro v hv
        by_cases hlt : v + step < M
        · rw [Nat.mod_eq_of_lt hlt]
          have : v + step + M - step = v + M := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
        · have hsub : (v + step) % M = v + step - M := by
            have hrew : v + step = (v + step - M) + M := by omega
            conv => lhs; rw [hrew]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub]
          have : v + step - M + M - step = v := by omega
          rw [this, Nat.mod_eq_of_lt hv]
      have r1 := hinv v1 h1
      have r2 := hinv v2 h2
      rw [heq] at r1; omega
    have heq1 := rangeCount_comp_eq_of_inj (m := M) (fun v => (v + step) % M)
      (fun v => decide ((v / b) % 3 = 1) && decide ((v / a) % 3 = (c + b % 3) % 3))
      (fun v _ => Nat.mod_lt _ hM_pos) hinj
    dsimp [cnt]
    rw [← heq1]
    apply rangeCount_congr
    intro v _
    rw [hshift_b v, hshift_a v]
    have hlt3 : (v / a) % 3 < 3 := Nat.mod_lt _ (by decide)
    have : ((v / a) % 3 = c) ↔ (((v / a) % 3 + b % 3) % 3 = (c + b % 3) % 3) := by omega
    simp [this]
  have htot : cnt 0 + cnt 1 + cnt 2 = a * b := by
    dsimp [cnt]
    unfold rangeCount
    rw [← rangeSum_add, ← rangeSum_add]
    have hc : rangeSum M (fun v =>
        (if (decide ((v / b) % 3 = 1) && decide ((v / a) % 3 = 0)) = true then 1 else 0) +
        (if (decide ((v / b) % 3 = 1) && decide ((v / a) % 3 = 1)) = true then 1 else 0) +
        (if (decide ((v / b) % 3 = 1) && decide ((v / a) % 3 = 2)) = true then 1 else 0)) =
        rangeCount M (fun v => decide ((v / b) % 3 = 1)) := by
      unfold rangeCount
      apply rangeSum_congr
      intro v _
      have hlt3 : (v / a) % 3 < 3 := Nat.mod_lt _ (by decide)
      cases hb1 : decide ((v / b) % 3 = 1) with
      | false => simp [hb1]
      | true =>
        have : (v / a) % 3 = 0 ∨ (v / a) % 3 = 1 ∨ (v / a) % 3 = 2 := by omega
        rcases this with h | h | h <;> simp [hb1, h]
    rw [hc]
    have hM_eq : M = (3 * a) * b := rfl
    unfold rangeCount
    rw [hM_eq, rangeSum_mul_split (3 * a) b]
    have hinner : rangeSum (3 * a) (fun q =>
        rangeSum b (fun s => if decide (((q * b + s) / b) % 3 = 1) = true then 1 else 0)) =
        rangeSum (3 * a) (fun q => (if decide (q % 3 = 1) = true then 1 else 0) * b) := by
      apply rangeSum_congr
      intro q _
      have hcon : rangeSum b (fun s => if decide (((q * b + s) / b) % 3 = 1) = true then 1 else 0) =
          rangeSum b (fun _ => if decide (q % 3 = 1) = true then 1 else 0) := by
        apply rangeSum_congr
        intro s hs
        have hd : (q * b + s) / b = q := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hs, Nat.zero_add]
        rw [hd]
      rw [hcon, rangeSum_const, Nat.mul_comm]
    rw [hinner]
    have hmul : ∀ m (f : Nat → Nat) (c : Nat), rangeSum m (fun i => f i * c) = rangeSum m f * c := by
      intro m f c
      induction m with
      | zero => simp [rangeSum]
      | succ k ih => simp only [rangeSum, ih, Nat.add_mul]
    rw [hmul]
    have h3a_cnt : rangeSum (3 * a) (fun q => if decide (q % 3 = 1) = true then 1 else 0) = a := by
      have : 3 * a = a * 3 := Nat.mul_comm 3 a
      rw [this, rangeSum_mul_split a 3]
      have h1 : rangeSum a (fun k => rangeSum 3 (fun r => if decide ((k * 3 + r) % 3 = 1) = true then 1 else 0)) =
          rangeSum a (fun _ => 1) := by
        apply rangeSum_congr
        intro k _
        simp only [rangeSum]
        have h1' : (k * 3 + 1) % 3 = 1 := by omega
        have h2 : (k * 3 + 2) % 3 = 2 := by omega
        simp [h1', h2]
      rw [h1, rangeSum_const, Nat.mul_one]
    rw [h3a_cnt]
  have hr0 := hrot 0 (by decide)
  have hr1 := hrot 1 (by decide)
  have hr2 := hrot 2 (by decide)
  have hsh : shakanC a b = cnt 1 := rfl
  rw [hsh]
  have hb12 : b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases hb12 with hb1 | hb2
  · rw [hb1] at hr0 hr1 hr2; simp at hr0 hr1 hr2; omega
  · rw [hb2] at hr0 hr1 hr2; simp at hr0 hr1 hr2; omega

/-- Helper for coprime `a, b` with `3 ∤ a` and `3 ∤ b`: exact interval count for residue `c < 3`. -/
theorem rangeCount_mod3_interval (a c : Nat) (hc : c < 3) (ha3 : a % 3 ≠ 0) :
    rangeCount a (fun j => decide (a ≤ 3 * j + c ∧ 3 * j + c < 2 * a)) =
    if a % 3 = 1 then (if c = 1 then a / 3 + 1 else a / 3)
    else (if c = 1 then a / 3 else a / 3 + 1) := by
  let q := a / 3
  have ha12 : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases ha12 with h1 | h2
  · have ha_eq : a = 3 * q + 1 := by omega
    have hc012 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hc012 with rfl | rfl | rfl
    · have heq : rangeCount a (fun j => decide (a ≤ 3 * j + 0 ∧ 3 * j + 0 < 2 * a)) =
          rangeCount a (fun j => decide (q + 1 ≤ j ∧ j < 2 * q + 1)) := by
        apply rangeCount_congr; intro j _
        exact decide_eq_decide.mpr (by omega)
      rw [heq, rangeCount_interval a (q + 1) (2 * q + 1) (by omega) (by omega)]
      simp [h1]; omega
    · have heq : rangeCount a (fun j => decide (a ≤ 3 * j + 1 ∧ 3 * j + 1 < 2 * a)) =
          rangeCount a (fun j => decide (q ≤ j ∧ j < 2 * q + 1)) := by
        apply rangeCount_congr; intro j _; simp [show (a ≤ 3 * j + 1 ∧ 3 * j + 1 < 2 * a) ↔ (q ≤ j ∧ j < 2 * q + 1) by omega]
      rw [heq, rangeCount_interval a q (2 * q + 1) (by omega) (by omega)]
      simp [h1]; omega
    · have heq : rangeCount a (fun j => decide (a ≤ 3 * j + 2 ∧ 3 * j + 2 < 2 * a)) =
          rangeCount a (fun j => decide (q ≤ j ∧ j < 2 * q)) := by
        apply rangeCount_congr; intro j _; simp [show (a ≤ 3 * j + 2 ∧ 3 * j + 2 < 2 * a) ↔ (q ≤ j ∧ j < 2 * q) by omega]
      rw [heq, rangeCount_interval a q (2 * q) (by omega) (by omega)]
      simp [h1]; omega
  · have ha_eq : a = 3 * q + 2 := by omega
    have hc012 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hc012 with rfl | rfl | rfl
    · have heq : rangeCount a (fun j => decide (a ≤ 3 * j + 0 ∧ 3 * j + 0 < 2 * a)) =
          rangeCount a (fun j => decide (q + 1 ≤ j ∧ j < 2 * q + 2)) := by
        apply rangeCount_congr; intro j _
        exact decide_eq_decide.mpr (by omega)
      rw [heq, rangeCount_interval a (q + 1) (2 * q + 2) (by omega) (by omega)]
      simp [h2]; omega
    · have heq : rangeCount a (fun j => decide (a ≤ 3 * j + 1 ∧ 3 * j + 1 < 2 * a)) =
          rangeCount a (fun j => decide (q + 1 ≤ j ∧ j < 2 * q + 1)) := by
        apply rangeCount_congr; intro j _; simp [show (a ≤ 3 * j + 1 ∧ 3 * j + 1 < 2 * a) ↔ (q + 1 ≤ j ∧ j < 2 * q + 1) by omega]
      rw [heq, rangeCount_interval a (q + 1) (2 * q + 1) (by omega) (by omega)]
      simp [h2]; omega
    · have heq : rangeCount a (fun j => decide (a ≤ 3 * j + 2 ∧ 3 * j + 2 < 2 * a)) =
          rangeCount a (fun j => decide (q ≤ j ∧ j < 2 * q + 1)) := by
        apply rangeCount_congr; intro j _; simp [show (a ≤ 3 * j + 2 ∧ 3 * j + 2 < 2 * a) ↔ (q ≤ j ∧ j < 2 * q + 1) by omega]
      rw [heq, rangeCount_interval a q (2 * q + 1) (by omega) (by omega)]
      simp [h2]; omega

/-- Core Discrete Shakan Identity: for coprime `a, b > 0`, `3 * C(a, b) = a * b + 2 * χ(a * b)`. -/
theorem three_mul_shakanC_eq {a b : Nat} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.gcd a b = 1) :
    (3 * shakanC a b : Int) = (a * b : Int) + 2 * chi3 (a * b) := by
  by_cases h3a : a % 3 = 0
  · have h3b : b % 3 ≠ 0 := by
      intro h3b
      have h3dvd : 3 ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3a) (Nat.dvd_of_mod_eq_zero h3b)
      rw [hcop] at h3dvd
      have := Nat.le_of_dvd (by decide) h3dvd; omega
    have h := three_mul_shakanC_of_dvd_three ha hb h3a h3b
    have hchi : chi3 (a * b) = 0 := by
      unfold chi3
      have : (a * b) % 3 = 0 := by rw [Nat.mul_mod, h3a]; simp
      simp [this]
    rw [hchi]; omega
  · by_cases h3b : b % 3 = 0
    · have h := three_mul_shakanC_of_dvd_three hb ha h3b h3a
      rw [shakanC_comm, Nat.mul_comm b a] at h
      have hchi : chi3 (a * b) = 0 := by
        unfold chi3
        have : (a * b) % 3 = 0 := by rw [Nat.mul_mod, h3b]; simp
        simp [this]
      rw [hchi]; omega
    · -- Both `3 ∤ a` and `3 ∤ b`: parameterize `v = (3*k + 1) * b + s` (`k < a, s < b`)
      have hC_eq : shakanC a b =
          rangeSum b (fun s =>
            rangeCount a (fun k => decide ((((3 * k + 1) * b + s) / a) % 3 = 1))) := by
        unfold shakanC rangeCount
        have hlen : 3 * a * b = (3 * a) * b := rfl
        rw [hlen, rangeSum_mul_split (3 * a) b]
        have hstep1 : rangeSum (3 * a) (fun q =>
            rangeSum b (fun s =>
              if (decide (((q * b + s) / b) % 3 = 1) && decide (((q * b + s) / a) % 3 = 1)) = true then 1 else 0)) =
            rangeSum (3 * a) (fun q =>
              if q % 3 = 1 then rangeSum b (fun s => if decide (((q * b + s) / a) % 3 = 1) = true then 1 else 0) else 0) := by
          apply rangeSum_congr
          intro q _
          by_cases hq1 : q % 3 = 1
          · simp only [hq1, ↓reduceIte]
            apply rangeSum_congr
            intro s hs
            have hd : (q * b + s) / b = q := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hs, Nat.zero_add]
            rw [hd, hq1]; simp
          · simp only [hq1, ↓reduceIte]
            have hz : rangeSum b (fun s =>
                if (decide (((q * b + s) / b) % 3 = 1) && decide (((q * b + s) / a) % 3 = 1)) = true then 1 else 0) =
                rangeSum b (fun _ => 0) := by
              apply rangeSum_congr
              intro s hs
              have hd : (q * b + s) / b = q := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hs, Nat.zero_add]
              rw [hd]; simp [hq1]
            rw [hz, rangeSum_const, Nat.mul_zero]
        rw [hstep1]
        have h3a_split : 3 * a = a * 3 := Nat.mul_comm 3 a
        rw [h3a_split, rangeSum_mul_split a 3]
        have hstep2 : rangeSum a (fun k =>
            rangeSum 3 (fun r =>
              if (k * 3 + r) % 3 = 1 then
                rangeSum b (fun s => if decide ((((k * 3 + r) * b + s) / a) % 3 = 1) = true then 1 else 0)
              else 0)) =
            rangeSum a (fun k =>
              rangeSum b (fun s => if decide ((((3 * k + 1) * b + s) / a) % 3 = 1) = true then 1 else 0)) := by
          apply rangeSum_congr
          intro k _
          simp only [rangeSum]
          have h0 : (k * 3) % 3 ≠ 1 := by omega
          have h1' : (k * 3 + 1) % 3 = 1 := by omega
          have h2 : (k * 3 + 2) % 3 ≠ 1 := by omega
          simp only [Nat.add_zero, h0, h1', h2, ↓reduceIte, Nat.zero_add]
          have hrew : k * 3 + 1 = 3 * k + 1 := by omega
          rw [hrew]
        rw [hstep2, rangeSum_swap]
      -- For each `s < b`, map `k ↦ (((3*k + 1)*b + s) % (3*a)) / 3` injectively into `[0, a)`
      have hinner : ∀ s, s < b →
          rangeCount a (fun k => decide ((((3 * k + 1) * b + s) / a) % 3 = 1)) =
          if a % 3 = 1 then (if (b + s) % 3 = 1 then a / 3 + 1 else a / 3)
          else (if (b + s) % 3 = 1 then a / 3 else a / 3 + 1) := by
        intro s _
        let c := (b + s) % 3
        let φ : Nat → Nat := fun k => (((3 * k + 1) * b + s) % (3 * a)) / 3
        have hmod3 : ∀ k, (((3 * k + 1) * b + s) % (3 * a)) % 3 = c := by
          intro k
          rw [Nat.mod_mod_of_dvd _ ⟨a, rfl⟩]
          dsimp [c]
          have : (3 * k + 1) * b + s = 3 * (k * b) + (b + s) := by
            rw [Nat.add_mul, Nat.one_mul]; ac_rfl
          rw [this, Nat.mul_add_mod]
        have hlt_a : ∀ k, k < a → φ k < a := by
          intro k _
          dsimp [φ]
          exact Nat.div_lt_of_lt_mul (by
            have : (((3 * k + 1) * b + s) % (3 * a)) < 3 * a := Nat.mod_lt _ (by omega)
            omega)
        have hinj : ∀ k1 k2, k1 < a → k2 < a → φ k1 = φ k2 → k1 = k2 := by
          intro k1 k2 hk1 hk2 heq
          have hm1 := Nat.div_add_mod (((3 * k1 + 1) * b + s) % (3 * a)) 3
          have hm2 := Nat.div_add_mod (((3 * k2 + 1) * b + s) % (3 * a)) 3
          have hmod_eq : ((3 * k1 + 1) * b + s) % (3 * a) = ((3 * k2 + 1) * b + s) % (3 * a) := by
            have hc1 := hmod3 k1
            have hc2 := hmod3 k2
            dsimp [φ] at heq
            omega
          -- Hence `3 * a` divides the difference `3 * b * |k1 - k2|`
          have hdvd_diff : ∀ u v, u < a → v < a → u ≤ v →
              ((3 * u + 1) * b + s) % (3 * a) = ((3 * v + 1) * b + s) % (3 * a) → u = v := by
            intro u v hu hv huv hmeq
            have h1 := Nat.div_add_mod ((3 * u + 1) * b + s) (3 * a)
            have h2 := Nat.div_add_mod ((3 * v + 1) * b + s) (3 * a)
            have hge : (3 * u + 1) * b + s ≤ (3 * v + 1) * b + s := by
              have : 3 * u + 1 ≤ 3 * v + 1 := by omega
              have : (3 * u + 1) * b ≤ (3 * v + 1) * b := Nat.mul_le_mul_right b this
              omega
            have hqle : ((3 * u + 1) * b + s) / (3 * a) ≤ ((3 * v + 1) * b + s) / (3 * a) :=
              Nat.div_le_div_right hge
            have hdiff : 3 * (b * (v - u)) = 3 * a * (((3 * v + 1) * b + s) / (3 * a) - ((3 * u + 1) * b + s) / (3 * a)) := by
              have hv_eq : (3 * v + 1) * b = (3 * u + 1) * b + 3 * (b * (v - u)) := by
                have hvu : 3 * v + 1 = (3 * u + 1) + 3 * (v - u) := by omega
                rw [hvu, Nat.add_mul]
                have : 3 * (v - u) * b = 3 * (b * (v - u)) := by ac_rfl
                omega
              have hsub : 3 * a * (((3 * v + 1) * b + s) / (3 * a) - ((3 * u + 1) * b + s) / (3 * a)) +
                  3 * a * (((3 * u + 1) * b + s) / (3 * a)) =
                  3 * a * (((3 * v + 1) * b + s) / (3 * a)) := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hqle]
              omega
            have hbdvd : a ∣ b * (v - u) := by
              refine ⟨((3 * v + 1) * b + s) / (3 * a) - ((3 * u + 1) * b + s) / (3 * a), ?_⟩
              have h3 : 3 * (b * (v - u)) = 3 * (a * (((3 * v + 1) * b + s) / (3 * a) - ((3 * u + 1) * b + s) / (3 * a))) := by
                rw [hdiff]; ac_rfl
              omega
            have hadvd : a ∣ v - u := dvd_of_gcd_one_dvd_mul hcop hbdvd
            by_cases h0 : v - u = 0
            · omega
            · have := Nat.le_of_dvd (by omega) hadvd; omega
          by_cases hle : k1 ≤ k2
          · exact hdvd_diff k1 k2 hk1 hk2 hle hmod_eq
          · exact (hdvd_diff k2 k1 hk2 hk1 (by omega) hmod_eq.symm).symm
        have hpred : ∀ k, k < a →
            decide ((((3 * k + 1) * b + s) / a) % 3 = 1) =
            decide (a ≤ 3 * φ k + c ∧ 3 * φ k + c < 2 * a) := by
          intro k _
          let z := (3 * k + 1) * b + s
          have hzc : 3 * φ k + c = z % (3 * a) := by
            dsimp [φ]
            rw [← hmod3 k]
            exact Nat.div_add_mod (z % (3 * a)) 3
          rw [hzc]
          have hdiv3 : (z / a) % 3 = (z % (3 * a)) / a := by
            have h1 := Nat.div_add_mod z (3 * a)
            have h2 : z = (z / (3 * a)) * (3 * a) + z % (3 * a) := by
              rw [Nat.mul_comm] at h1; exact h1.symm
            have hdiv : z / a = (z / (3 * a)) * 3 + (z % (3 * a)) / a := by
              conv => lhs; rw [h2]
              have h3 : (z / (3 * a)) * (3 * a) = ((z / (3 * a)) * 3) * a := by ac_rfl
              rw [h3, Nat.add_comm, Nat.add_mul_div_right _ _ ha, Nat.add_comm]
            rw [hdiv, Nat.mul_comm (z / (3 * a)) 3, Nat.mul_add_mod]
            have hlt3 : (z % (3 * a)) / a < 3 := by
              have := Nat.mod_lt z (show 0 < 3 * a by omega)
              exact Nat.div_lt_of_lt_mul (by omega)
            exact Nat.mod_eq_of_lt hlt3
          rw [hdiv3]
          have hiff : ((z % (3 * a)) / a = 1) ↔ (a ≤ z % (3 * a) ∧ z % (3 * a) < 2 * a) := by
            have hdm := Nat.div_add_mod (z % (3 * a)) a
            have hmlt := Nat.mod_lt (z % (3 * a)) ha
            constructor
            · intro h; rw [h] at hdm; omega
            · intro ⟨hlo, hhi⟩
              by_cases h0 : (z % (3 * a)) / a = 0
              · rw [h0] at hdm; omega
              · by_cases h2 : 2 ≤ (z % (3 * a)) / a
                · have : a * 2 ≤ a * ((z % (3 * a)) / a) := Nat.mul_le_mul_left a h2
                  omega
                · omega
          simp [hiff]
        rw [rangeCount_congr hpred]
        rw [rangeCount_comp_eq_of_inj φ (fun j => decide (a ≤ 3 * j + c ∧ 3 * j + c < 2 * a)) hlt_a hinj]
        exact rangeCount_mod3_interval a c (Nat.mod_lt _ (by decide)) h3a
      rw [hC_eq, rangeSum_congr hinner]
      -- Sum over `s < b` with `b = 3 * qb + rb`
      let qb := b / 3
      let rb := b % 3
      have hb_eq : b = 3 * qb + rb := by dsimp [qb, rb]; omega
      have hsum_block : ∀ (f : Nat → Nat),
          rangeSum (3 * qb + rb) (fun s => f ((b + s) % 3)) =
          qb * (f 0 + f 1 + f 2) + rangeSum rb (fun s => f ((rb + s) % 3)) := by
        intro f
        have hsplit : ∀ m k, rangeSum (m + k) (fun s => f ((b + s) % 3)) =
            rangeSum m (fun s => f ((b + s) % 3)) + rangeSum k (fun s => f ((b + (m + s)) % 3)) := by
          intro m k
          induction k with
          | zero => simp [rangeSum]
          | succ j ih =>
            change rangeSum (m + j) (fun s => f ((b + s) % 3)) + f ((b + (m + j)) % 3) =
              rangeSum m (fun s => f ((b + s) % 3)) +
              (rangeSum j (fun s => f ((b + (m + s)) % 3)) + f ((b + (m + j)) % 3))
            rw [ih, Nat.add_assoc]
        rw [hsplit (3 * qb) rb]
        have h1 : rangeSum (3 * qb) (fun s => f ((b + s) % 3)) = qb * (f 0 + f 1 + f 2) := by
          have : 3 * qb = qb * 3 := Nat.mul_comm 3 qb
          rw [this, rangeSum_mul_split qb 3]
          have hcon : rangeSum qb (fun u => rangeSum 3 (fun r => f ((b + (u * 3 + r)) % 3))) =
              rangeSum qb (fun _ => f 0 + f 1 + f 2) := by
            apply rangeSum_congr
            intro u _
            simp only [rangeSum]
            have hrb : b % 3 = 1 ∨ b % 3 = 2 := by omega
            rcases hrb with h | h
            · have e0 : (b + (u * 3 + 0)) % 3 = 1 := by omega
              have e1 : (b + (u * 3 + 1)) % 3 = 2 := by omega
              have e2 : (b + (u * 3 + 2)) % 3 = 0 := by omega
              rw [e0, e1, e2]; omega
            · have e0 : (b + (u * 3 + 0)) % 3 = 2 := by omega
              have e1 : (b + (u * 3 + 1)) % 3 = 0 := by omega
              have e2 : (b + (u * 3 + 2)) % 3 = 1 := by omega
              rw [e0, e1, e2]; omega
          rw [hcon, rangeSum_const]
        have h2 : rangeSum rb (fun s => f ((b + (3 * qb + s)) % 3)) =
            rangeSum rb (fun s => f ((rb + s) % 3)) := by
          apply rangeSum_congr
          intro s _
          have : (b + (3 * qb + s)) % 3 = (rb + s) % 3 := by dsimp [rb]; omega
          rw [this]
        rw [h1, h2]
      let f : Nat → Nat := fun c =>
        if a % 3 = 1 then (if c = 1 then a / 3 + 1 else a / 3)
        else (if c = 1 then a / 3 else a / 3 + 1)
      have htot : rangeSum b (fun s => f ((b + s) % 3)) =
          qb * (f 0 + f 1 + f 2) + rangeSum rb (fun s => f ((rb + s) % 3)) := by
        have hlen : rangeSum b (fun s => f ((b + s) % 3)) =
            rangeSum (3 * qb + rb) (fun s => f ((b + s) % 3)) := congrArg (fun m => rangeSum m _) hb_eq
        rw [hlen]
        exact hsum_block f
      change (3 * rangeSum b (fun s => f ((b + s) % 3)) : Int) = _
      rw [htot]
      have ha12 : a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hb12 : rb = 1 ∨ rb = 2 := by dsimp [rb]; omega
      have hqa : a = 3 * (a / 3) + a % 3 := by omega
      rcases ha12 with ha1 | ha2 <;> rcases hb12 with hb1 | hb2
      · have hab : (a * b) % 3 = 1 := by rw [Nat.mul_mod, ha1]; dsimp [rb] at hb1; rw [hb1]
        have hchi : chi3 (a * b) = 1 := by unfold chi3; simp [hab]
        have hf0 : f 0 = a / 3 := by simp [f, ha1]
        have hf1 : f 1 = a / 3 + 1 := by simp [f, ha1]
        have hf2 : f 2 = a / 3 := by simp [f, ha1]
        have hrem : rangeSum rb (fun s => f ((rb + s) % 3)) = a / 3 + 1 := by
          rw [hb1]; simp [rangeSum, hf1]
        rw [hchi, hf0, hf1, hf2, hrem]
        have hmul_ab : a * b = 3 * a * qb + a := by
          rw [hb_eq, hb1, Nat.mul_add, Nat.mul_one]; ac_rfl
        have hqba : qb * (a / 3 + (a / 3 + 1) + a / 3) = a * qb := by
          rw [Nat.mul_comm]; congr 1; omega
        rw [hqba]
        have hnat : 3 * (a * qb + (a / 3 + 1)) = a * b + 2 := by
          rw [hmul_ab]
          have h3 : 3 * (a * qb) = 3 * a * qb := by ac_rfl
          omega
        have hint : ((3 * (a * qb + (a / 3 + 1)) : Nat) : Int) = ((a * b + 2 : Nat) : Int) :=
          congrArg Nat.cast hnat
        simp only [Int.natCast_mul, Int.natCast_add] at hint
        omega
      · have hab : (a * b) % 3 = 2 := by rw [Nat.mul_mod, ha1]; dsimp [rb] at hb2; rw [hb2]
        have hchi : chi3 (a * b) = -1 := by unfold chi3; simp [hab]
        have hf0 : f 0 = a / 3 := by simp [f, ha1]
        have hf1 : f 1 = a / 3 + 1 := by simp [f, ha1]
        have hf2 : f 2 = a / 3 := by simp [f, ha1]
        have hrem : rangeSum rb (fun s => f ((rb + s) % 3)) = a / 3 + a / 3 := by
          rw [hb2]; simp [rangeSum, hf2, hf0]
        rw [hchi, hf0, hf1, hf2, hrem]
        have hmul_ab : a * b = 3 * a * qb + 2 * a := by
          rw [hb_eq, hb2, Nat.mul_add]; ac_rfl
        have hqba : qb * (a / 3 + (a / 3 + 1) + a / 3) = a * qb := by
          rw [Nat.mul_comm]; congr 1; omega
        rw [hqba]
        have hnat : 3 * (a * qb + (a / 3 + a / 3)) + 2 = a * b := by
          rw [hmul_ab]
          have h3 : 3 * (a * qb) = 3 * a * qb := by ac_rfl
          omega
        have hint : ((3 * (a * qb + (a / 3 + a / 3)) + 2 : Nat) : Int) = ((a * b : Nat) : Int) :=
          congrArg Nat.cast hnat
        simp only [Int.natCast_mul, Int.natCast_add] at hint
        omega
      · have hab : (a * b) % 3 = 2 := by rw [Nat.mul_mod, ha2]; dsimp [rb] at hb1; rw [hb1]
        have hchi : chi3 (a * b) = -1 := by unfold chi3; simp [hab]
        have hf0 : f 0 = a / 3 + 1 := by simp [f, ha2]
        have hf1 : f 1 = a / 3 := by simp [f, ha2]
        have hf2 : f 2 = a / 3 + 1 := by simp [f, ha2]
        have hrem : rangeSum rb (fun s => f ((rb + s) % 3)) = a / 3 := by
          rw [hb1]; simp [rangeSum, hf1]
        rw [hchi, hf0, hf1, hf2, hrem]
        have hmul_ab : a * b = 3 * a * qb + a := by
          rw [hb_eq, hb1, Nat.mul_add, Nat.mul_one]; ac_rfl
        have hqba : qb * (a / 3 + 1 + a / 3 + (a / 3 + 1)) = a * qb := by
          rw [Nat.mul_comm]; congr 1; omega
        rw [hqba]
        have hnat : 3 * (a * qb + a / 3) + 2 = a * b := by
          rw [hmul_ab]
          have h3 : 3 * (a * qb) = 3 * a * qb := by ac_rfl
          omega
        have hint : ((3 * (a * qb + a / 3) + 2 : Nat) : Int) = ((a * b : Nat) : Int) :=
          congrArg Nat.cast hnat
        simp only [Int.natCast_mul, Int.natCast_add] at hint
        omega
      · have hab : (a * b) % 3 = 1 := by rw [Nat.mul_mod, ha2]; dsimp [rb] at hb2; rw [hb2]
        have hchi : chi3 (a * b) = 1 := by unfold chi3; simp [hab]
        have hf0 : f 0 = a / 3 + 1 := by simp [f, ha2]
        have hf1 : f 1 = a / 3 := by simp [f, ha2]
        have hf2 : f 2 = a / 3 + 1 := by simp [f, ha2]
        have hrem : rangeSum rb (fun s => f ((rb + s) % 3)) = (a / 3 + 1) + (a / 3 + 1) := by
          rw [hb2]; simp [rangeSum, hf2, hf0]
        rw [hchi, hf0, hf1, hf2, hrem]
        have hmul_ab : a * b = 3 * a * qb + 2 * a := by
          rw [hb_eq, hb2, Nat.mul_add]; ac_rfl
        have hqba : qb * (a / 3 + 1 + a / 3 + (a / 3 + 1)) = a * qb := by
          rw [Nat.mul_comm]; congr 1; omega
        rw [hqba]
        have hnat : 3 * (a * qb + ((a / 3 + 1) + (a / 3 + 1))) = a * b + 2 := by
          rw [hmul_ab]
          have h3 : 3 * (a * qb) = 3 * a * qb := by ac_rfl
          omega
        have hint : ((3 * (a * qb + ((a / 3 + 1) + (a / 3 + 1))) : Nat) : Int) = ((a * b + 2 : Nat) : Int) :=
          congrArg Nat.cast hnat
        simp only [Int.natCast_mul, Int.natCast_add] at hint
        omega

/-- Theorem 4.1 (Exact Discrete Shakan Pairwise Formula on `torusQ n`):
    For `1 ≤ x, y ≤ n` with `g = gcd x y`, `a = x / g`, `b = y / g`:
    `9 * a * b * pairCount n x y = torusQ n * (a * b + 2 * chi3 (a * b))`. -/
theorem nine_mul_pairCount_eq {n x y : Nat} (hx : 0 < x) (hy : 0 < y) (hxn : x ≤ n) (hyn : y ≤ n) :
    let g := Nat.gcd x y
    let a := x / g
    let b := y / g
    (9 * a * b * pairCount n x y : Int) = (torusQ n : Int) * ((a * b : Int) + 2 * chi3 (a * b)) := by
  intro g a b
  let Q := torusQ n
  have hQ : 0 < Q := torusQ_pos n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hgx : g * a = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hgy : g * b = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have ha_pos : 0 < a := by
    by_cases h0 : a = 0
    · rw [h0, Nat.mul_zero] at hgx; omega
    · exact Nat.pos_of_ne_zero h0
  have hb_pos : 0 < b := by
    by_cases h0 : b = 0
    · rw [h0, Nat.mul_zero] at hgy; omega
    · exact Nat.pos_of_ne_zero h0
  have hcop : Nat.gcd a b = 1 := gcd_div_gcd_eq_one hx
  have hlcm : a * b * g ∣ fact n :=
    lcm_dvd_of_dvd hx (dvd_fact_of_pos_le hx hxn) (dvd_fact_of_pos_le hy hyn)
  rcases hlcm with ⟨K, hK⟩
  have hQ_eq : Q = g * ((3 * a * b) * K) := by
    dsimp [Q, torusQ]; rw [hK]; ac_rfl
  have hK_pos : 0 < K := by
    by_cases h0 : K = 0; · rw [h0, Nat.mul_zero, Nat.mul_zero] at hQ_eq; omega
    · omega
  have hdx : stepD Q x = b * K := by
    unfold stepD
    have : Q = (3 * x) * (b * K) := by rw [hQ_eq, ← hgx]; ac_rfl
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  have hdy : stepD Q y = a * K := by
    unfold stepD
    have : Q = (3 * y) * (a * K) := by rw [hQ_eq, ← hgy]; ac_rfl
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  have hfactor : pairCount n x y = g * K * shakanC a b := by
    unfold pairCount shakanC rangeCount
    change rangeSum Q _ = _
    rw [hQ_eq, rangeSum_mul_split g ((3 * a * b) * K)]
    have houter : rangeSum g (fun u =>
        rangeSum ((3 * a * b) * K) (fun w =>
          if (decide (qClass Q x (u * ((3 * a * b) * K) + w) = 1) &&
              decide (qClass Q y (u * ((3 * a * b) * K) + w) = 1)) = true then 1 else 0)) =
        rangeSum g (fun _ => K * rangeSum (3 * a * b) (fun v =>
          if (decide ((v / b) % 3 = 1) && decide ((v / a) % 3 = 1)) = true then 1 else 0)) := by
      apply rangeSum_congr
      intro u _
      rw [rangeSum_mul_split (3 * a * b) K]
      have hmid : rangeSum (3 * a * b) (fun v =>
          rangeSum K (fun s =>
            if (decide (qClass Q x (u * ((3 * a * b) * K) + (v * K + s)) = 1) &&
                decide (qClass Q y (u * ((3 * a * b) * K) + (v * K + s)) = 1)) = true then 1 else 0)) =
          rangeSum (3 * a * b) (fun v =>
            K * (if (decide ((v / b) % 3 = 1) && decide ((v / a) % 3 = 1)) = true then 1 else 0)) := by
        apply rangeSum_congr
        intro v _
        have hcon : rangeSum K (fun s =>
            if (decide (qClass Q x (u * ((3 * a * b) * K) + (v * K + s)) = 1) &&
                decide (qClass Q y (u * ((3 * a * b) * K) + (v * K + s)) = 1)) = true then 1 else 0) =
            rangeSum K (fun _ =>
              if (decide ((v / b) % 3 = 1) && decide ((v / a) % 3 = 1)) = true then 1 else 0) := by
          apply rangeSum_congr
          intro s hs
          have hqx : qClass Q x (u * ((3 * a * b) * K) + (v * K + s)) = (v / b) % 3 := by
            unfold qClass
            rw [hdx]
            have hrew : u * ((3 * a * b) * K) + (v * K + s) = (v * K + s) + (u * (3 * a)) * (b * K) := by ac_rfl
            rw [hrew, Nat.add_mul_div_right _ _ (Nat.mul_pos hb_pos hK_pos)]
            have hvdiv : (v * K + s) / (b * K) = v / b := by
              have h1 : (v * K + s) / K = v := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK_pos, Nat.div_eq_of_lt hs, Nat.zero_add]
              rw [Nat.mul_comm b K, ← Nat.div_div_eq_div_mul, h1]
            rw [hvdiv]
            have : u * (3 * a) = 3 * (u * a) := by ac_rfl
            rw [this]; omega
          have hqy : qClass Q y (u * ((3 * a * b) * K) + (v * K + s)) = (v / a) % 3 := by
            unfold qClass
            rw [hdy]
            have hrew : u * ((3 * a * b) * K) + (v * K + s) = (v * K + s) + (u * (3 * b)) * (a * K) := by ac_rfl
            rw [hrew, Nat.add_mul_div_right _ _ (Nat.mul_pos ha_pos hK_pos)]
            have hvdiv : (v * K + s) / (a * K) = v / a := by
              have h1 : (v * K + s) / K = v := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK_pos, Nat.div_eq_of_lt hs, Nat.zero_add]
              rw [Nat.mul_comm a K, ← Nat.div_div_eq_div_mul, h1]
            rw [hvdiv]
            have : u * (3 * b) = 3 * (u * b) := by ac_rfl
            rw [this]; omega
          rw [hqx, hqy]
        rw [hcon, rangeSum_const]
      rw [hmid, rangeSum_mul_left]
    rw [houter, rangeSum_const]
    ac_rfl
  rw [hfactor]
  have hsh := three_mul_shakanC_eq ha_pos hb_pos hcop
  have hnat : 9 * a * b * (g * K * shakanC a b) = Q * (3 * shakanC a b) := by
    rw [hQ_eq]; ac_rfl
  have hL : (9 : Int) * (a : Int) * (b : Int) * ((g * K * shakanC a b : Nat) : Int) =
      (Q : Int) * (3 * (shakanC a b : Int)) := by
    have hcast : ((9 * a * b * (g * K * shakanC a b) : Nat) : Int) = ((Q * (3 * shakanC a b) : Nat) : Int) :=
      congrArg Nat.cast hnat
    simp only [Int.natCast_mul] at hcast
    exact hcast
  change (9 : Int) * (a : Int) * (b : Int) * ((g * K * shakanC a b : Nat) : Int) = _
  rw [hL, hsh]

/-! ## Section 4: Universal Dual Weight Verification `M(S) ≥ -310 * Q` -/

/-- Exact scaled Fourier dual weight `M(S) = (-1)^|S| * (687 * N_0(S) - 444 * N_1(S))`. -/
def weightM (n : Nat) (S : Subset n) : Int :=
  (if subCard S % 2 = 0 then 1 else -1) * (687 * (countN n S 0 : Int) - 444 * (countN n S 1 : Int))

/-- Helper: Kronecker delta sum `∑_{j < m} [k = j] = 1` for `k < m`. -/
theorem rangeSum_kronecker (m k : Nat) (hk : k < m) :
    rangeSum m (fun j => if decide (k = j) = true then 1 else 0) = 1 := by
  induction m with
  | zero => omega
  | succ m' ih =>
    simp only [rangeSum]
    by_cases hkm : k = m'
    · subst hkm
      have hz : rangeSum k (fun j => if decide (k = j) = true then 1 else 0) = 0 := by
        have : rangeSum k (fun j => if decide (k = j) = true then 1 else 0) = rangeSum k (fun _ => 0) := by
          apply rangeSum_congr; intro j hj; simp [show k ≠ j by omega]
        rw [this, rangeSum_const, Nat.mul_zero]
      rw [hz]; simp
    · have ih' := ih (by omega)
      rw [ih']; simp [hkm]

/-- Helper: weighted Kronecker sum `∑_{j < m} j * [k = j] = k` for `k < m`. -/
theorem rangeSum_kronecker_val (m k : Nat) (hk : k < m) :
    rangeSum m (fun j => j * (if decide (k = j) = true then 1 else 0)) = k := by
  induction m with
  | zero => omega
  | succ m' ih =>
    simp only [rangeSum]
    by_cases hkm : k = m'
    · subst hkm
      have hz : rangeSum k (fun j => j * (if decide (k = j) = true then 1 else 0)) = 0 := by
        have : rangeSum k (fun j => j * (if decide (k = j) = true then 1 else 0)) = rangeSum k (fun _ => 0) := by
          apply rangeSum_congr; intro j hj; simp [show k ≠ j by omega]
        rw [this, rangeSum_const, Nat.mul_zero]
      rw [hz]; simp
    · have ih' := ih (by omega)
      rw [ih']; simp [hkm]

/-- Total count `∑_{j = 0}^k N_j(S) = Q`. -/
theorem sum_countN_eq_Q (n : Nat) (S : Subset n) :
    rangeSum (subCard S + 1) (fun j => countN n S j) = torusQ n := by
  unfold countN rangeCount
  rw [rangeSum_swap]
  have h1 : rangeSum (torusQ n) (fun r =>
      rangeSum (subCard S + 1) (fun j => if decide (interCard S (torusSet n r) = j) = true then 1 else 0)) =
      rangeSum (torusQ n) (fun _ => 1) := by
    apply rangeSum_congr
    intro r _
    exact rangeSum_kronecker (subCard S + 1) (interCard S (torusSet n r))
      (Nat.lt_succ_of_le (interCard_le_subCard S (torusSet n r)))
  rw [h1, rangeSum_const, Nat.mul_one]

/-- Weighted count `∑_{j = 0}^k j * N_j(S) = ∑_{r < Q} |S ∩ T_r|`. -/
theorem sum_mul_countN_eq_sum_interCard (n : Nat) (S : Subset n) :
    rangeSum (subCard S + 1) (fun j => j * countN n S j) =
    rangeSum (torusQ n) (fun r => interCard S (torusSet n r)) := by
  unfold countN rangeCount
  have h1 : rangeSum (subCard S + 1) (fun j =>
      j * rangeSum (torusQ n) (fun r => if decide (interCard S (torusSet n r) = j) = true then 1 else 0)) =
      rangeSum (subCard S + 1) (fun j =>
      rangeSum (torusQ n) (fun r => j * (if decide (interCard S (torusSet n r) = j) = true then 1 else 0))) := by
    apply rangeSum_congr
    intro j _
    rw [rangeSum_mul_left]
  rw [h1, rangeSum_swap]
  apply rangeSum_congr
  intro r _
  exact rangeSum_kronecker_val (subCard S + 1) (interCard S (torusSet n r))
    (Nat.lt_succ_of_le (interCard_le_subCard S (torusSet n r)))

/-- Exact pairwise upper bounds from Shakan's formula for `0 < x < y ≤ n`. -/
theorem pairCount_upper_bounds {n x y : Nat} (hx : 0 < x) (hxy : x < y) (hyn : y ≤ n) :
    6 * pairCount n x y ≤ torusQ n ∧
    (y ≠ 4 * x → 7 * pairCount n x y ≤ torusQ n) ∧
    (y ≠ 4 * x → y ≠ 7 * x → 15 * pairCount n x y ≤ 2 * torusQ n) ∧
    (16 * x ≤ y → 8 * pairCount n x y ≤ torusQ n) := by
  have hy : 0 < y := by omega
  have hxn : x ≤ n := by omega
  have hsh := nine_mul_pairCount_eq hx hy hxn hyn
  dsimp only at hsh
  let g := Nat.gcd x y
  let a := x / g
  let b := y / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hgx : g * a = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hgy : g * b = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have ha_pos : 0 < a := by
    by_cases h0 : a = 0; · rw [h0, Nat.mul_zero] at hgx; omega
    · exact Nat.pos_of_ne_zero h0
  have hab_lt : a < b := by
    by_cases hge : b ≤ a
    · have : g * b ≤ g * a := Nat.mul_le_mul_left g hge; omega
    · omega
  have hab_ge2 : 2 ≤ a * b := by
    have : 1 * 2 ≤ a * b := Nat.mul_le_mul ha_pos (by omega)
    omega
  let N := pairCount n x y
  let Q := torusQ n
  have hcop : Nat.gcd a b = 1 := gcd_div_gcd_eq_one hx
  have hsh' : (9 * a * b * N : Int) = (Q : Int) * ((a * b : Int) + 2 * chi3 (a * b)) := hsh
  have hmul_pos : 0 < a * b := by omega
  by_cases hm1 : (a * b) % 3 = 1
  · have hchi : chi3 (a * b) = 1 := by unfold chi3; simp [hm1]
    rw [hchi] at hsh'
    have hnat : 9 * (a * b) * N = Q * (a * b + 2) := by
      have : (9 * (a * b) * N : Int) = (Q * (a * b + 2) : Int) := by
        have h1 : (9 * a * b * N : Int) = (9 * (a * b) * N : Int) := by
          have : 9 * a * b * N = 9 * (a * b) * N := by ac_rfl
          exact_mod_cast this
        rw [← h1, hsh']; simp [Int.mul_one]
      exact_mod_cast this
    have hab_ge4 : 4 ≤ a * b := by omega
    have hnot4 : y ≠ 4 * x → a * b ≠ 4 := by
      intro hne h4
      have ha1 : a = 1 := by
        by_cases h2 : 2 ≤ a
        · have : 2 * 3 ≤ a * b := Nat.mul_le_mul h2 (by omega); omega
        · omega
      have hb4 : b = 4 := by rw [ha1, Nat.one_mul] at h4; exact h4
      have : y = 4 * x := by rw [← hgy, ← hgx, ha1, hb4]; omega
      exact hne this
    have hnot7 : y ≠ 7 * x → a * b ≠ 7 := by
      intro hne h7
      have ha1 : a = 1 := by
        by_cases h2 : 2 ≤ a
        · have h3 : 3 ≤ b := by omega
          by_cases h2' : a = 2
          · rw [h2'] at h7; omega
          · have : 3 * 4 ≤ a * b := Nat.mul_le_mul (by omega) (by omega); omega
        · omega
      have hb7 : b = 7 := by rw [ha1, Nat.one_mul] at h7; exact h7
      have : y = 7 * x := by rw [← hgy, ← hgx, ha1, hb7]; omega
      exact hne this
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : (a * b) * (6 * N) ≤ (a * b) * Q := by
        have hL : (a * b) * (6 * N) * 3 = 2 * (9 * (a * b) * N) := by ac_rfl
        have hR : 2 * (Q * (a * b + 2)) ≤ 3 * ((a * b) * Q) := by
          have : 2 * (a * b + 2) ≤ 3 * (a * b) := by omega
          have := Nat.mul_le_mul_left Q this
          have hA : Q * (2 * (a * b + 2)) = 2 * (Q * (a * b + 2)) := by ac_rfl
          have hB : Q * (3 * (a * b)) = 3 * ((a * b) * Q) := by ac_rfl
          omega
        omega
      exact Nat.le_of_mul_le_mul_left h1 hmul_pos
    · intro hne4
      have hne4' := hnot4 hne4
      have hge7 : 7 ≤ a * b := by omega
      have h1 : (a * b) * (7 * N) ≤ (a * b) * Q := by
        have hL : (a * b) * (7 * N) * 9 = 7 * (9 * (a * b) * N) := by ac_rfl
        have hR : 7 * (Q * (a * b + 2)) ≤ 9 * ((a * b) * Q) := by
          have : 7 * (a * b + 2) ≤ 9 * (a * b) := by omega
          have := Nat.mul_le_mul_left Q this
          have hA : Q * (7 * (a * b + 2)) = 7 * (Q * (a * b + 2)) := by ac_rfl
          have hB : Q * (9 * (a * b)) = 9 * ((a * b) * Q) := by ac_rfl
          omega
        omega
      exact Nat.le_of_mul_le_mul_left h1 hmul_pos
    · intro hne4 hne7
      have hne4' := hnot4 hne4
      have hne7' := hnot7 hne7
      have hge10 : 10 ≤ a * b := by omega
      have h1 : (a * b) * (15 * N) ≤ (a * b) * (2 * Q) := by
        have hL : (a * b) * (15 * N) * 3 = 5 * (9 * (a * b) * N) := by ac_rfl
        have hR : 5 * (Q * (a * b + 2)) ≤ 3 * ((a * b) * (2 * Q)) := by
          have : 5 * (a * b + 2) ≤ 6 * (a * b) := by omega
          have := Nat.mul_le_mul_left Q this
          have hA : Q * (5 * (a * b + 2)) = 5 * (Q * (a * b + 2)) := by ac_rfl
          have hB : Q * (6 * (a * b)) = 3 * ((a * b) * (2 * Q)) := by ac_rfl
          omega
        omega
      exact Nat.le_of_mul_le_mul_left h1 hmul_pos
    · intro h16
      have h16b : 16 * a ≤ b := by
        have : g * (16 * a) ≤ g * b := by
          have : g * (16 * a) = 16 * (g * a) := by ac_rfl
          omega
        exact Nat.le_of_mul_le_mul_left this hg_pos
      have hge16 : 16 ≤ a * b := by
        have : 1 * 16 ≤ a * b := Nat.mul_le_mul ha_pos (by omega)
        omega
      have h1 : (a * b) * (8 * N) ≤ (a * b) * Q := by
        have hL : (a * b) * (8 * N) * 9 = 8 * (9 * (a * b) * N) := by ac_rfl
        have hR : 8 * (Q * (a * b + 2)) ≤ 9 * ((a * b) * Q) := by
          have : 8 * (a * b + 2) ≤ 9 * (a * b) := by omega
          have := Nat.mul_le_mul_left Q this
          have hA : Q * (8 * (a * b + 2)) = 8 * (Q * (a * b + 2)) := by ac_rfl
          have hB : Q * (9 * (a * b)) = 9 * ((a * b) * Q) := by ac_rfl
          omega
        omega
      exact Nat.le_of_mul_le_mul_left h1 hmul_pos
  · have hchi_le : chi3 (a * b) ≤ 0 := by
      unfold chi3
      by_cases h0 : (a * b) % 3 = 0
      · simp [h0]
      · simp [h0, hm1]
    have h9le : 9 * N ≤ Q := by
      have h1 : (a * b : Int) * (9 * N : Int) ≤ (a * b : Int) * (Q : Int) := by
        have hL : (a * b : Int) * (9 * N : Int) = (9 * a * b * N : Int) := by
          have : a * b * (9 * N) = 9 * a * b * N := by ac_rfl
          exact_mod_cast this
        rw [hL, hsh']
        have h2 : (a * b : Int) + 2 * chi3 (a * b) ≤ (a * b : Int) := by omega
        have hQ0 : (0 : Int) ≤ (Q : Int) := Int.natCast_nonneg Q
        have := Int.mul_le_mul_of_nonneg_left h2 hQ0
        have hR : (Q : Int) * (a * b : Int) = (a * b : Int) * (Q : Int) := Int.mul_comm _ _
        omega
      have hnat : a * b * (9 * N) ≤ a * b * Q := by exact_mod_cast h1
      exact Nat.le_of_mul_le_mul_left hnat hmul_pos
    refine ⟨by omega, fun _ => by omega, fun _ _ => by omega, fun _ => by omega⟩

/-- Helper: cardinality of an explicit 3-element subset `{x0, x1, x2}` (`x0 < x1 < x2`). -/
def tripleSub {n : Nat} (x0 x1 x2 : Fin n) : Subset n :=
  fun i => decide (i = x0) || decide (i = x1) || decide (i = x2)

theorem subCard_tripleSub {n : Nat} {x0 x1 x2 : Fin n}
    (h01 : x0.val < x1.val) (h12 : x1.val < x2.val) :
    subCard (tripleSub x0 x1 x2) = 3 := by
  have haux : ∀ m (a b c : Nat), a < b → b < c →
      rangeSum m (fun i => if i = a ∨ i = b ∨ i = c then 1 else 0) =
      (if a < m then 1 else 0) + (if b < m then 1 else 0) + (if c < m then 1 else 0) := by
    intro m a b c hab hbc
    induction m with
    | zero => simp [rangeSum]
    | succ k ih =>
      simp only [rangeSum, ih]
      by_cases ha : k = a
      · subst ha; simp [show ¬(k < k) by omega, show ¬(b < k) by omega, show ¬(b < k + 1) by omega,
          show ¬(c < k) by omega, show ¬(c < k + 1) by omega]
      · by_cases hb : k = b
        · subst hb
          have ha1 : a < k := by omega
          have ha2 : a < k + 1 := by omega
          simp [ha1, ha2, show ¬(k < k) by omega, show ¬(c < k) by omega, show ¬(c < k + 1) by omega]
        · by_cases hc : k = c
          · subst hc
            have ha1 : a < k := by omega
            have ha2 : a < k + 1 := by omega
            have hb1 : b < k := by omega
            have hb2 : b < k + 1 := by omega
            simp [ha1, ha2, hb1, hb2, show ¬(k < k) by omega]
          · have h1 : (a < k + 1) ↔ (a < k) := by omega
            have h2 : (b < k + 1) ↔ (b < k) := by omega
            have h3 : (c < k + 1) ↔ (c < k) := by omega
            simp [ha, hb, hc, h1, h2, h3]
  unfold subCard rangeCount
  have hcon : rangeSum n (fun i => if (if h : i < n then tripleSub x0 x1 x2 ⟨i, h⟩ else false) = true then 1 else 0) =
      rangeSum n (fun i => if i = x0.val ∨ i = x1.val ∨ i = x2.val then 1 else 0) := by
    apply rangeSum_congr
    intro i hi
    simp only [hi, ↓reduceDIte, tripleSub]
    have hiff : ((decide (⟨i, hi⟩ = x0) || decide (⟨i, hi⟩ = x1) || decide (⟨i, hi⟩ = x2)) = true) ↔
        (i = x0.val ∨ i = x1.val ∨ i = x2.val) := by
      simp [Fin.ext_iff, Bool.or_eq_true, or_assoc]
    simp [hiff]
  rw [hcon, haux n x0.val x1.val x2.val h01 h12]
  simp [x0.isLt, x1.isLt, x2.isLt]

theorem interCard_tripleSub {n : Nat} {x0 x1 x2 : Fin n}
    (h01 : x0.val < x1.val) (h12 : x1.val < x2.val) (T : Subset n) :
    interCard (tripleSub x0 x1 x2) T =
    (if T x0 = true then 1 else 0) + (if T x1 = true then 1 else 0) + (if T x2 = true then 1 else 0) := by
  have haux : ∀ m (a b c : Nat) (f : Nat → Nat), a < b → b < c →
      (∀ i, i < m → i ≠ a → i ≠ b → i ≠ c → f i = 0) →
      rangeSum m f = (if a < m then f a else 0) + (if b < m then f b else 0) + (if c < m then f c else 0) := by
    intro m a b c f hab hbc hz
    induction m with
    | zero => simp [rangeSum]
    | succ k ih =>
      simp only [rangeSum]
      rw [ih (fun i hi => hz i (Nat.lt_succ_of_lt hi))]
      by_cases ha : k = a
      · subst ha; simp [show ¬(k < k) by omega, show ¬(b < k) by omega, show ¬(b < k + 1) by omega,
          show ¬(c < k) by omega, show ¬(c < k + 1) by omega]
      · by_cases hb : k = b
        · subst hb
          have ha1 : a < k := by omega
          have ha2 : a < k + 1 := by omega
          simp [ha1, ha2, show ¬(k < k) by omega, show ¬(c < k) by omega, show ¬(c < k + 1) by omega]
        · by_cases hc : k = c
          · subst hc
            have ha1 : a < k := by omega
            have ha2 : a < k + 1 := by omega
            have hb1 : b < k := by omega
            have hb2 : b < k + 1 := by omega
            simp [ha1, ha2, hb1, hb2, show ¬(k < k) by omega]
          · rw [hz k (Nat.lt_succ_self k) ha hb hc]
            have h1 : (a < k + 1) ↔ (a < k) := by omega
            have h2 : (b < k + 1) ↔ (b < k) := by omega
            have h3 : (c < k + 1) ↔ (c < k) := by omega
            simp [h1, h2, h3]
  unfold interCard subCard rangeCount
  rw [haux n x0.val x1.val x2.val _ h01 h12]
  · simp [x0.isLt, x1.isLt, x2.isLt, interSubset, tripleSub]
  · intro i hi h0 h1 h2
    have htf : tripleSub x0 x1 x2 ⟨i, hi⟩ = false := by
      unfold tripleSub
      simp [Fin.ext_iff, h0, h1, h2]
    simp [hi, interSubset, htf]

/-- Core triple inequality: `N_0({x0, x1, x2}) ≤ N_{x0,x1} + N_{x0,x2} + N_{x1,x2}`. -/
theorem triple_N0_le_pairSum {n : Nat} {x0 x1 x2 : Fin n}
    (h01 : x0.val < x1.val) (h12 : x1.val < x2.val) :
    countN n (tripleSub x0 x1 x2) 0 ≤
    pairCount n (x0.val + 1) (x1.val + 1) +
    pairCount n (x0.val + 1) (x2.val + 1) +
    pairCount n (x1.val + 1) (x2.val + 1) := by
  let T := tripleSub x0 x1 x2
  have hcard : subCard T = 3 := subCard_tripleSub h01 h12
  have hsum := sum_countN_eq_Q n T
  have hwt := sum_mul_countN_eq_sum_interCard n T
  have hmarg := three_mul_sum_interCard n T
  rw [hcard] at hsum hwt hmarg
  simp only [rangeSum, Nat.zero_add, Nat.zero_mul, Nat.one_mul] at hsum hwt
  have hN0_eq : countN n T 0 = countN n T 2 + 2 * countN n T 3 := by omega
  rw [hN0_eq]
  unfold countN pairCount rangeCount
  rw [← rangeSum_mul_left, ← rangeSum_add, ← rangeSum_add, ← rangeSum_add]
  apply rangeSum_le_rangeSum
  intro r _
  have hic := interCard_tripleSub h01 h12 (torusSet n r)
  change (if decide (interCard T (torusSet n r) = 2) = true then 1 else 0) +
      2 * (if decide (interCard T (torusSet n r) = 3) = true then 1 else 0) ≤ _
  rw [hic]
  dsimp only [torusSet]
  by_cases h0 : qClass (torusQ n) (x0.val + 1) r = 1 <;>
    by_cases h1 : qClass (torusQ n) (x1.val + 1) r = 1 <;>
    by_cases h2 : qClass (torusQ n) (x2.val + 1) r = 1 <;>
    simp [h0, h1, h2]

/-- Monotonicity of `N_0`: if `T ⊆ S`, then `N_0(S) ≤ N_0(T)`. -/
theorem countN_zero_mono {n : Nat} {T S : Subset n}
    (hsub : ∀ i : Fin n, T i = true → S i = true) :
    countN n S 0 ≤ countN n T 0 := by
  unfold countN
  apply rangeCount_le_of_imp
  intro r _ h0
  rw [decide_eq_true_eq] at h0 ⊢
  rw [interCard_eq_zero_iff] at h0 ⊢
  intro i hTi
  exact h0 i (hsub i hTi)

/-- Multiplier-chain lemma on 5 strictly increasing positive integers:
    the number of pairs `(i < j)` with `a_j = m * a_i` is at most 4, and equals 4 iff `a_{i+1} = m * a_i` for all `i`. -/
theorem mult_chain_five {m a0 a1 a2 a3 a4 : Nat} (hm : 2 ≤ m)
    (_h0 : 0 < a0) (h01 : a0 < a1) (h12 : a1 < a2) (h23 : a2 < a3) (h34 : a3 < a4) :
    let e (u v : Nat) : Nat := if v = m * u then 1 else 0
    let c := e a0 a1 + e a0 a2 + e a0 a3 + e a0 a4 +
             e a1 a2 + e a1 a3 + e a1 a4 +
             e a2 a3 + e a2 a4 +
             e a3 a4
    c ≤ 4 ∧ (c = 4 → a1 = m * a0 ∧ a2 = m * a1 ∧ a3 = m * a2 ∧ a4 = m * a3) := by
  intro e c
  have r0 : e a0 a1 + e a0 a2 + e a0 a3 + e a0 a4 ≤ 1 := by
    dsimp [e]; split <;> split <;> split <;> split <;> omega
  have r1 : e a1 a2 + e a1 a3 + e a1 a4 ≤ 1 := by
    dsimp [e]; split <;> split <;> split <;> omega
  have r2 : e a2 a3 + e a2 a4 ≤ 1 := by
    dsimp [e]; split <;> split <;> omega
  have r3 : e a3 a4 ≤ 1 := by
    dsimp [e]; split <;> omega
  constructor
  · omega
  · intro hc4
    have hr0 : e a0 a1 + e a0 a2 + e a0 a3 + e a0 a4 = 1 := by omega
    have hr1 : e a1 a2 + e a1 a3 + e a1 a4 = 1 := by omega
    have hr2 : e a2 a3 + e a2 a4 = 1 := by omega
    have hr3 : e a3 a4 = 1 := by omega
    have h34_eq : a4 = m * a3 := by dsimp [e] at hr3; split at hr3 <;> omega
    have h23_eq : a3 = m * a2 := by
      have hlt : m * a2 < m * a3 := Nat.mul_lt_mul_of_pos_left h23 (by omega)
      dsimp [e] at hr2; split at hr2 <;> split at hr2 <;> omega
    have h12_eq : a2 = m * a1 := by
      have hlt : m * a1 < m * a2 := Nat.mul_lt_mul_of_pos_left h12 (by omega)
      dsimp [e] at hr1; split at hr1 <;> split at hr1 <;> split at hr1 <;> omega
    have h01_eq : a1 = m * a0 := by
      have hlt : m * a0 < m * a1 := Nat.mul_lt_mul_of_pos_left h01 (by omega)
      dsimp [e] at hr0; split at hr0 <;> split at hr0 <;> split at hr0 <;> split at hr0 <;> omega
    exact ⟨h01_eq, h12_eq, h23_eq, h34_eq⟩

/-- Pairwise 840-scaled bound for any `0 < x < y ≤ n`:
    `840 * pairCount n x y ≤ (112 + 28 * [y = 4*x] + 8 * [y = 7*x]) * Q`. -/
theorem pairCount_840_bound {n x y : Nat} (hx : 0 < x) (hxy : x < y) (hyn : y ≤ n) :
    840 * pairCount n x y ≤
    (112 + (if y = 4 * x then 28 else 0) + (if y = 7 * x then 8 else 0)) * torusQ n := by
  rcases pairCount_upper_bounds hx hxy hyn with ⟨h6, h7, h15, _⟩
  split
  · next h4 =>
    have hne7 : y ≠ 7 * x := by omega
    simp [hne7]; omega
  · next h4 =>
    split
    · next h7e => have := h7 h4; omega
    · next h7e => have := h15 h4 h7e; omega

/-- Helper: `IsStrictlyInc` implies `a < b` for any earlier element `a` and later element `b`. -/
theorem strictlyInc_head_lt_mem {n : Nat} {a : Fin n} {l : List (Fin n)}
    (hinc : IsStrictlyInc (a :: l)) : ∀ b, b ∈ l → a.val < b.val := by
  induction l generalizing a with
  | nil => intro b hb; cases hb
  | cons x xs ih =>
    intro b hb
    rcases hinc with ⟨hax, hrest⟩
    cases hb with
    | head => exact hax
    | tail _ hmem =>
      have hxb := ih hrest b hmem
      omega

/-- Core Theorem (Universal Dual Weight Lower Bound):
    For EVERY `n : Nat` and EVERY `S : Subset n`, `weightM n S ≥ -310 * Q(n)`. -/
theorem weightM_ge_neg_310_Q (n : Nat) (S : Subset n) :
    -310 * (torusQ n : Int) ≤ weightM n S := by
  let Q := torusQ n
  let k := subCard S
  unfold weightM
  change -310 * (Q : Int) ≤ (if k % 2 = 0 then 1 else -1) * (687 * (countN n S 0 : Int) - 444 * (countN n S 1 : Int))
  by_cases hk0 : k = 0
  · simp [hk0]
    have hsum := sum_countN_eq_Q n S
    change rangeSum (k + 1) _ = Q at hsum
    rw [hk0] at hsum; simp only [rangeSum, Nat.zero_add] at hsum
    have hN1 : countN n S 1 = 0 := by
      unfold countN rangeCount
      have hz : rangeSum Q (fun r => if decide (interCard S (torusSet n r) = 1) = true then 1 else 0) =
          rangeSum Q (fun _ => 0) := by
        apply rangeSum_congr; intro r _
        have hle := interCard_le_subCard S (torusSet n r)
        change interCard S (torusSet n r) ≤ k at hle
        simp [show interCard S (torusSet n r) ≠ 1 by omega]
      rw [hz, rangeSum_const, Nat.mul_zero]
    rw [hsum, hN1]; omega
  · by_cases hk1 : k = 1
    · have hsum := sum_countN_eq_Q n S
      have hwt := sum_mul_countN_eq_sum_interCard n S
      have hmarg := three_mul_sum_interCard n S
      change rangeSum (k + 1) _ = Q at hsum
      change rangeSum (k + 1) _ = _ at hwt
      change 3 * _ = k * Q at hmarg
      rw [hk1] at hsum hwt hmarg
      simp only [rangeSum, Nat.zero_add, Nat.zero_mul, Nat.one_mul] at hsum hwt
      simp [hk1]; omega
    · by_cases hk2 : k = 2
      · have hwt := sum_mul_countN_eq_sum_interCard n S
        have hmarg := three_mul_sum_interCard n S
        change rangeSum (k + 1) _ = _ at hwt
        change 3 * _ = k * Q at hmarg
        rw [hk2] at hwt hmarg
        simp only [rangeSum, Nat.zero_add, Nat.zero_mul, Nat.one_mul] at hwt
        simp [hk2]; omega
      · by_cases hk3 : k = 3
        · have hsum := sum_countN_eq_Q n S
          have hwt := sum_mul_countN_eq_sum_interCard n S
          have hmarg := three_mul_sum_interCard n S
          change rangeSum (k + 1) _ = Q at hsum
          change rangeSum (k + 1) _ = _ at hwt
          change 3 * _ = k * Q at hmarg
          rw [hk3] at hsum hwt hmarg
          simp only [rangeSum, Nat.zero_add, Nat.zero_mul, Nat.one_mul] at hsum hwt
          -- Extract the 3 strictly increasing elements of `S`
          have hlen : (elementsOf S).length = 3 := by rw [elementsOf_length]; exact hk3
          have hinc := elementsOf_strictlyInc S
          have hmem := mem_elementsOf_iff S
          match hel : elementsOf S with
          | [x0, x1, x2] =>
            rw [hel] at hinc hmem
            have h01 : x0.val < x1.val := hinc x0 x1 [] [] [x2] rfl
            have h12 : x1.val < x2.val := hinc x1 x2 [x0] [] [] rfl
            have hS_eq : S = tripleSub x0 x1 x2 := by
              funext i
              cases hSi : S i with
              | true =>
                have hm := (hmem i).mpr hSi
                unfold tripleSub
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl <;> simp
              | false =>
                unfold tripleSub
                cases ht : (decide (i = x0) || decide (i = x1) || decide (i = x2)) with
                | false => rfl
                | true =>
                  exfalso
                  simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
                  have hm : i ∈ [x0, x1, x2] := by
                    rcases ht with (rfl | rfl) | rfl <;> simp
                  have hSi' := (hmem i).mp hm
                  rw [hSi] at hSi'; cases hSi'
            have hN0_le : countN n S 0 ≤
                pairCount n (x0.val + 1) (x1.val + 1) +
                pairCount n (x0.val + 1) (x2.val + 1) +
                pairCount n (x1.val + 1) (x2.val + 1) := by
              rw [hS_eq]; exact triple_N0_le_pairSum h01 h12
            let a0 := x0.val + 1; let a1 := x1.val + 1; let a2 := x2.val + 1
            change countN n S 0 ≤ pairCount n a0 a1 + pairCount n a0 a2 + pairCount n a1 a2 at hN0_le
            rcases pairCount_upper_bounds (n := n) (x := a0) (y := a1) (by omega) (by omega) x1.isLt with ⟨p01_6, p01_7, _, _⟩
            rcases pairCount_upper_bounds (n := n) (x := a0) (y := a2) (by omega) (by omega) x2.isLt with ⟨p02_6, p02_7, _, p02_8⟩
            rcases pairCount_upper_bounds (n := n) (x := a1) (y := a2) (by omega) (by omega) x2.isLt with ⟨p12_6, p12_7, _, _⟩
            have h24 : 24 * countN n S 0 ≤ 11 * Q := by
              by_cases h1 : a1 = 4 * a0
              · by_cases h2 : a2 = 4 * a1
                · have h16 : 16 * a0 ≤ a2 := by omega
                  have := p02_8 h16
                  omega
                · have hne02 : a2 ≠ 4 * a0 := by omega
                  have := p02_7 hne02
                  have := p12_7 h2
                  omega
              · by_cases h2 : a2 = 4 * a1
                · have hne02 : a2 ≠ 4 * a0 := by omega
                  have := p01_7 h1
                  have := p02_7 hne02
                  omega
                · have := p01_7 h1
                  have := p12_7 h2
                  omega
            simp [hk3]; omega
          | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
            rw [hel] at hlen; simp at hlen
        · by_cases hk4 : k = 4
          · have hsum := sum_countN_eq_Q n S
            have hwt := sum_mul_countN_eq_sum_interCard n S
            have hmarg := three_mul_sum_interCard n S
            change rangeSum (k + 1) _ = Q at hsum
            change rangeSum (k + 1) _ = _ at hwt
            change 3 * _ = k * Q at hmarg
            rw [hk4] at hsum hwt hmarg
            simp only [rangeSum, Nat.zero_add, Nat.zero_mul, Nat.one_mul] at hsum hwt
            have hN4 := two_mul_Nk_le_N0 S (by omega)
            change 2 * countN n S k ≤ countN n S 0 at hN4
            rw [hk4] at hN4
            have hN1 := N1_le_16_mul_N0_of_card_four S hk4
            simp [hk4]; omega
          · by_cases hpar : k % 2 = 0
            · -- All even `k ≥ 6`
              have hk6 : 6 ≤ k := by omega
              have hpt : ∀ r, r < Q →
                  (k - 2) * (if decide (interCard S (torusSet n r) = 0) = true then 1 else 0) +
                  (k - 3) * (if decide (interCard S (torusSet n r) = 1) = true then 1 else 0) +
                  interCard S (torusSet n r) ≤
                  (k - 2) +
                  (if decide (interCard S (torusSet n r) = k - 1) = true then 1 else 0) +
                  2 * (if decide (interCard S (torusSet n r) = k) = true then 1 else 0) := by
                intro r _
                have hle : interCard S (torusSet n r) ≤ k := interCard_le_subCard S (torusSet n r)
                by_cases j0 : interCard S (torusSet n r) = 0
                · simp [j0]; omega
                · by_cases j1 : interCard S (torusSet n r) = 1
                  · simp [j1]; omega
                  · by_cases jk1 : interCard S (torusSet n r) = k - 1
                    · simp [jk1, show k - 1 ≠ 0 by omega, show k - 1 ≠ 1 by omega, show k - 1 ≠ k by omega]; omega
                    · by_cases jk : interCard S (torusSet n r) = k
                      · simp [jk, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ k - 1 by omega]; omega
                      · simp [j0, j1, jk1, jk]; omega
              have hsum_le := rangeSum_le_rangeSum hpt
              rw [rangeSum_add, rangeSum_add, rangeSum_mul_left, rangeSum_mul_left,
                  rangeSum_add, rangeSum_add, rangeSum_const, rangeSum_mul_left] at hsum_le
              change (k - 2) * countN n S 0 + (k - 3) * countN n S 1 +
                  rangeSum Q (fun r => interCard S (torusSet n r)) ≤
                  Q * (k - 2) + countN n S (k - 1) + 2 * countN n S k at hsum_le
              have hmarg := three_mul_sum_interCard n S
              change 3 * rangeSum Q (fun r => interCard S (torusSet n r)) = k * Q at hmarg
              have hNk := two_mul_Nk_le_N0 S (by omega)
              have hNk1 := Nk_sub_one_le_k_mul_N0 S (by omega)
              change 2 * countN n S k ≤ countN n S 0 at hNk
              change countN n S (k - 1) ≤ k * countN n S 0 at hNk1
              -- Multiply `hsum_le` by 3 and eliminate `rangeSum Q interCard`, `N_{k-1}`, `N_k`
              have h3 : 3 * ((k - 3) * countN n S 1) ≤ 2 * (k - 3) * Q + 9 * countN n S 0 := by
                have hQmul : 3 * (Q * (k - 2)) = 3 * (k - 2) * Q := by ac_rfl
                have hA : 3 * ((k - 2) * countN n S 0) = (3 * k - 6) * countN n S 0 := by
                  have : 3 * (k - 2) = 3 * k - 6 := by omega
                  rw [← Nat.mul_assoc, this]
                have hB : 3 * (k * countN n S 0) = (3 * k) * countN n S 0 := by ac_rfl
                have hC : 3 * (k - 2) * Q = (3 * k - 6) * Q := by
                  have : 3 * (k - 2) = 3 * k - 6 := by omega
                  rw [this]
                have hD : (3 * k - 6) * Q = k * Q + 2 * (k - 3) * Q := by
                  have : 3 * k - 6 = k + 2 * (k - 3) := by omega
                  rw [this, Nat.add_mul]
                have hE : (3 * k) * countN n S 0 = (3 * k - 6) * countN n S 0 + 6 * countN n S 0 := by
                  have : 3 * k = (3 * k - 6) + 6 := by omega
                  conv => lhs; rw [this]
                  rw [Nat.add_mul]
                omega
              have hstep : (k - 3) * (3 * countN n S 1) ≤ (k - 3) * (2 * Q + 3 * countN n S 0) := by
                have h9 : 9 * countN n S 0 ≤ 3 * (k - 3) * countN n S 0 :=
                  Nat.mul_le_mul_right (countN n S 0) (by omega)
                have hL : (k - 3) * (3 * countN n S 1) = 3 * ((k - 3) * countN n S 1) := by ac_rfl
                have hR : (k - 3) * (2 * Q + 3 * countN n S 0) = 2 * (k - 3) * Q + 3 * (k - 3) * countN n S 0 := by
                  rw [Nat.mul_add]; have h1 : (k - 3) * (2 * Q) = 2 * (k - 3) * Q := by ac_rfl
                  have h2 : (k - 3) * (3 * countN n S 0) = 3 * (k - 3) * countN n S 0 := by ac_rfl
                  omega
                omega
              have hfin : 3 * countN n S 1 ≤ 2 * Q + 3 * countN n S 0 :=
                Nat.le_of_mul_le_mul_left hstep (by omega)
              simp [hpar]; omega
            · -- All odd `k ≥ 5`
              have hk5 : 5 ≤ k := by omega
              have hlen : 5 ≤ (elementsOf S).length := by rw [elementsOf_length]; exact hk5
              have hinc := elementsOf_strictlyInc S
              have hmem := mem_elementsOf_iff S
              match hel : elementsOf S with
              | x0 :: x1 :: x2 :: x3 :: x4 :: rest =>
                rw [hel] at hinc hmem
                have h01 : x0.val < x1.val := hinc x0 x1 [] [] (x2 :: x3 :: x4 :: rest) rfl
                have h12 : x1.val < x2.val := hinc x1 x2 [x0] [] (x3 :: x4 :: rest) rfl
                have h23 : x2.val < x3.val := hinc x2 x3 [x0, x1] [] (x4 :: rest) rfl
                have h34 : x3.val < x4.val := hinc x3 x4 [x0, x1, x2] [] rest rfl
                have hsub3 : ∀ a b c : Fin n, a ∈ [x0, x1, x2, x3, x4] → b ∈ [x0, x1, x2, x3, x4] → c ∈ [x0, x1, x2, x3, x4] →
                    ∀ i, tripleSub a b c i = true → S i = true := by
                  intro a b c ha hb hc i hti
                  unfold tripleSub at hti
                  simp only [Bool.or_eq_true, decide_eq_true_eq] at hti
                  apply (hmem i).mp
                  have hlift : ∀ u, u ∈ [x0, x1, x2, x3, x4] → u ∈ x0 :: x1 :: x2 :: x3 :: x4 :: rest := by
                    intro u hu
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
                    rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp
                  rcases hti with (rfl | rfl) | rfl
                  · exact hlift i ha
                  · exact hlift i hb
                  · exact hlift i hc
                have htr : ∀ a b c : Fin n, a ∈ [x0, x1, x2, x3, x4] → b ∈ [x0, x1, x2, x3, x4] → c ∈ [x0, x1, x2, x3, x4] →
                    a.val < b.val → b.val < c.val →
                    countN n S 0 ≤ pairCount n (a.val + 1) (b.val + 1) +
                      pairCount n (a.val + 1) (c.val + 1) + pairCount n (b.val + 1) (c.val + 1) := by
                  intro a b c ha hb hc hab hbc
                  exact Nat.le_trans (countN_zero_mono (hsub3 a b c ha hb hc)) (triple_N0_le_pairSum hab hbc)
                -- Apply to all 10 triples of `{x0, x1, x2, x3, x4}`
                have t012 := htr x0 x1 x2 (by simp) (by simp) (by simp) h01 h12
                have t013 := htr x0 x1 x3 (by simp) (by simp) (by simp) h01 (by omega)
                have t014 := htr x0 x1 x4 (by simp) (by simp) (by simp) h01 (by omega)
                have t023 := htr x0 x2 x3 (by simp) (by simp) (by simp) (by omega) h23
                have t024 := htr x0 x2 x4 (by simp) (by simp) (by simp) (by omega) (by omega)
                have t034 := htr x0 x3 x4 (by simp) (by simp) (by simp) (by omega) h34
                have t123 := htr x1 x2 x3 (by simp) (by simp) (by simp) h12 h23
                have t124 := htr x1 x2 x4 (by simp) (by simp) (by simp) h12 (by omega)
                have t134 := htr x1 x3 x4 (by simp) (by simp) (by simp) (by omega) h34
                have t234 := htr x2 x3 x4 (by simp) (by simp) (by simp) h23 h34
                let a0 := x0.val + 1; let a1 := x1.val + 1; let a2 := x2.val + 1
                let a3 := x3.val + 1; let a4 := x4.val + 1
                let p01 := pairCount n a0 a1; let p02 := pairCount n a0 a2
                let p03 := pairCount n a0 a3; let p04 := pairCount n a0 a4
                let p12 := pairCount n a1 a2; let p13 := pairCount n a1 a3
                let p14 := pairCount n a1 a4; let p23 := pairCount n a2 a3
                let p24 := pairCount n a2 a4; let p34 := pairCount n a3 a4
                let sum10 := p01 + p02 + p03 + p04 + p12 + p13 + p14 + p23 + p24 + p34
                have h10 : 10 * countN n S 0 ≤ 3 * sum10 := by
                  dsimp [sum10, p01, p02, p03, p04, p12, p13, p14, p23, p24, p34, a0, a1, a2, a3, a4]
                  omega
                have h840_sum : 840 * sum10 ≤ 1228 * Q := by
                  rcases mult_chain_five (m := 4) (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4)
                    (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) with ⟨hc4_le, hc4_eq⟩
                  rcases mult_chain_five (m := 7) (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4)
                    (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) with ⟨hc7_le, hc7_eq⟩
                  dsimp only at hc4_le hc4_eq hc7_le hc7_eq
                  by_cases h4eq : (if a1 = 4 * a0 then 1 else 0) + (if a2 = 4 * a0 then 1 else 0) +
                      (if a3 = 4 * a0 then 1 else 0) + (if a4 = 4 * a0 then 1 else 0) +
                      (if a2 = 4 * a1 then 1 else 0) + (if a3 = 4 * a1 then 1 else 0) +
                      (if a4 = 4 * a1 then 1 else 0) + (if a3 = 4 * a2 then 1 else 0) +
                      (if a4 = 4 * a2 then 1 else 0) + (if a4 = 4 * a3 then 1 else 0) = 4
                  · rcases hc4_eq h4eq with ⟨e1, e2, e3, e4⟩
                    have b01 := (pairCount_upper_bounds (n := n) (x := a0) (y := a1) (by omega) (by omega) x1.isLt).1
                    have b12 := (pairCount_upper_bounds (n := n) (x := a1) (y := a2) (by omega) (by omega) x2.isLt).1
                    have b23 := (pairCount_upper_bounds (n := n) (x := a2) (y := a3) (by omega) (by omega) x3.isLt).1
                    have b34 := (pairCount_upper_bounds (n := n) (x := a3) (y := a4) (by omega) (by omega) x4.isLt).1
                    have b02 := (pairCount_upper_bounds (n := n) (x := a0) (y := a2) (by omega) (by omega) x2.isLt).2.2.2 (by omega)
                    have b03 := (pairCount_upper_bounds (n := n) (x := a0) (y := a3) (by omega) (by omega) x3.isLt).2.2.2 (by omega)
                    have b04 := (pairCount_upper_bounds (n := n) (x := a0) (y := a4) (by omega) (by omega) x4.isLt).2.2.2 (by omega)
                    have b13 := (pairCount_upper_bounds (n := n) (x := a1) (y := a3) (by omega) (by omega) x3.isLt).2.2.2 (by omega)
                    have b14 := (pairCount_upper_bounds (n := n) (x := a1) (y := a4) (by omega) (by omega) x4.isLt).2.2.2 (by omega)
                    have b24 := (pairCount_upper_bounds (n := n) (x := a2) (y := a4) (by omega) (by omega) x4.isLt).2.2.2 (by omega)
                    dsimp [sum10, p01, p02, p03, p04, p12, p13, p14, p23, p24, p34]
                    omega
                  · by_cases h7eq : (if a1 = 7 * a0 then 1 else 0) + (if a2 = 7 * a0 then 1 else 0) +
                        (if a3 = 7 * a0 then 1 else 0) + (if a4 = 7 * a0 then 1 else 0) +
                        (if a2 = 7 * a1 then 1 else 0) + (if a3 = 7 * a1 then 1 else 0) +
                        (if a4 = 7 * a1 then 1 else 0) + (if a3 = 7 * a2 then 1 else 0) +
                        (if a4 = 7 * a2 then 1 else 0) + (if a4 = 7 * a3 then 1 else 0) = 4
                    · rcases hc7_eq h7eq with ⟨e1, e2, e3, e4⟩
                      have b01 := (pairCount_upper_bounds (n := n) (x := a0) (y := a1) (by omega) (by omega) x1.isLt).2.1 (by omega)
                      have b12 := (pairCount_upper_bounds (n := n) (x := a1) (y := a2) (by omega) (by omega) x2.isLt).2.1 (by omega)
                      have b23 := (pairCount_upper_bounds (n := n) (x := a2) (y := a3) (by omega) (by omega) x3.isLt).2.1 (by omega)
                      have b34 := (pairCount_upper_bounds (n := n) (x := a3) (y := a4) (by omega) (by omega) x4.isLt).2.1 (by omega)
                      have b02 := (pairCount_upper_bounds (n := n) (x := a0) (y := a2) (by omega) (by omega) x2.isLt).2.2.1 (by omega) (by omega)
                      have b03 := (pairCount_upper_bounds (n := n) (x := a0) (y := a3) (by omega) (by omega) x3.isLt).2.2.1 (by omega) (by omega)
                      have b04 := (pairCount_upper_bounds (n := n) (x := a0) (y := a4) (by omega) (by omega) x4.isLt).2.2.1 (by omega) (by omega)
                      have b13 := (pairCount_upper_bounds (n := n) (x := a1) (y := a3) (by omega) (by omega) x3.isLt).2.2.1 (by omega) (by omega)
                      have b14 := (pairCount_upper_bounds (n := n) (x := a1) (y := a4) (by omega) (by omega) x4.isLt).2.2.1 (by omega) (by omega)
                      have b24 := (pairCount_upper_bounds (n := n) (x := a2) (y := a4) (by omega) (by omega) x4.isLt).2.2.1 (by omega) (by omega)
                      dsimp [sum10, p01, p02, p03, p04, p12, p13, p14, p23, p24, p34]
                      omega
                    · have b01 := pairCount_840_bound (n := n) (x := a0) (y := a1) (by omega) (by omega) x1.isLt
                      have b02 := pairCount_840_bound (n := n) (x := a0) (y := a2) (by omega) (by omega) x2.isLt
                      have b03 := pairCount_840_bound (n := n) (x := a0) (y := a3) (by omega) (by omega) x3.isLt
                      have b04 := pairCount_840_bound (n := n) (x := a0) (y := a4) (by omega) (by omega) x4.isLt
                      have b12 := pairCount_840_bound (n := n) (x := a1) (y := a2) (by omega) (by omega) x2.isLt
                      have b13 := pairCount_840_bound (n := n) (x := a1) (y := a3) (by omega) (by omega) x3.isLt
                      have b14 := pairCount_840_bound (n := n) (x := a1) (y := a4) (by omega) (by omega) x4.isLt
                      have b23 := pairCount_840_bound (n := n) (x := a2) (y := a3) (by omega) (by omega) x3.isLt
                      have b24 := pairCount_840_bound (n := n) (x := a2) (y := a4) (by omega) (by omega) x4.isLt
                      have b34 := pairCount_840_bound (n := n) (x := a3) (y := a4) (by omega) (by omega) x4.isLt
                      have hcoef : ∀ (p q : Prop) [Decidable p] [Decidable q],
                          (112 + (if p then 28 else 0) + (if q then 8 else 0)) * Q =
                          112 * Q + (if p then 1 else 0) * (28 * Q) + (if q then 1 else 0) * (8 * Q) := by
                        intro p q _ _
                        by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] <;> omega
                      rw [hcoef] at b01 b02 b03 b04 b12 b13 b14 b23 b24 b34
                      have hc4_3 : ((if a1 = 4 * a0 then 1 else 0) + (if a2 = 4 * a0 then 1 else 0) +
                          (if a3 = 4 * a0 then 1 else 0) + (if a4 = 4 * a0 then 1 else 0) +
                          (if a2 = 4 * a1 then 1 else 0) + (if a3 = 4 * a1 then 1 else 0) +
                          (if a4 = 4 * a1 then 1 else 0) + (if a3 = 4 * a2 then 1 else 0) +
                          (if a4 = 4 * a2 then 1 else 0) + (if a4 = 4 * a3 then 1 else 0)) * (28 * Q) ≤ 3 * (28 * Q) :=
                        Nat.mul_le_mul_right (28 * Q) (by omega)
                      have hc7_3 : ((if a1 = 7 * a0 then 1 else 0) + (if a2 = 7 * a0 then 1 else 0) +
                          (if a3 = 7 * a0 then 1 else 0) + (if a4 = 7 * a0 then 1 else 0) +
                          (if a2 = 7 * a1 then 1 else 0) + (if a3 = 7 * a1 then 1 else 0) +
                          (if a4 = 7 * a1 then 1 else 0) + (if a3 = 7 * a2 then 1 else 0) +
                          (if a4 = 7 * a2 then 1 else 0) + (if a4 = 7 * a3 then 1 else 0)) * (8 * Q) ≤ 3 * (8 * Q) :=
                        Nat.mul_le_mul_right (8 * Q) (by omega)
                      simp only [Nat.add_mul] at hc4_3 hc7_3
                      dsimp [sum10, p01, p02, p03, p04, p12, p13, p14, p23, p24, p34]
                      omega
                have h700 : 700 * countN n S 0 ≤ 307 * Q := by omega
                simp [hpar]; omega
              | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] =>
                rw [hel] at hlen; simp at hlen

/-! ## Section 5: Finite Walsh–Hadamard Parseval & Main Bound `997 * |F| ≤ 310 * 2^n` -/

/-- The empty subset of `{1, ..., n}`. -/
def emptySub (n : Nat) : Subset n := fun _ => false

/-- Extend a subset of `{1, ..., n}` to `{1, ..., n + 1}` with bit `b` at index `n`. -/
def extSub {n : Nat} (b : Bool) (S : Subset n) : Subset (n + 1) :=
  fun i => if h : i.val < n then S ⟨i.val, h⟩ else b

/-- Restrict a subset of `{1, ..., n + 1}` to `{1, ..., n}`. -/
def restSub {n : Nat} (S : Subset (n + 1)) : Subset n :=
  fun i => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

/-- Canonical enumeration of all `2^n` subsets of `{1, ..., n}`, with `emptySub n` at the head. -/
def allSubsets : (n : Nat) → List (Subset n)
  | 0 => [emptySub 0]
  | n + 1 => (allSubsets n).map (extSub false) ++ (allSubsets n).map (extSub true)

/-- Symmetric difference `A △ B`. -/
def symDiff {n : Nat} (A B : Subset n) : Subset n :=
  fun i => xor (A i) (B i)

/-- Flip membership of a single coordinate `i0 : Fin n` in subset `S`. -/
def flipBit {n : Nat} (i0 : Fin n) (S : Subset n) : Subset n :=
  fun i => if i = i0 then !(S i) else S i

/-- Integer sum over a list. -/
def listSumInt {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + listSumInt xs f

/-- Integer sum over `{0, ..., m - 1}`. -/
def rangeSumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => rangeSumInt m f + f m

/-- Exact cardinality of a family `F : Family n`, counting subsets in `allSubsets n` where `F A = true`. -/
def famCard {n : Nat} (F : Family n) : Nat :=
  ((allSubsets n).filter F).length

/-- Exact Walsh–Hadamard character `(-1)^{|S ∩ A|}`. -/
def chiW {n : Nat} (S A : Subset n) : Int :=
  if interCard S A % 2 = 0 then 1 else -1

/-- Unnormalized Walsh–Hadamard coefficient `f̂(S) = ∑_{A ∈ F} (-1)^{|S ∩ A|}`. -/
def fhat {n : Nat} (F : Family n) (S : Subset n) : Int :=
  listSumInt (allSubsets n) (fun A => if F A = true then chiW S A else 0)

/-- Single-torus-point contribution to `weightM n S`:
    `(-1)^{|S|} * (687 * [|S ∩ T| = 0] - 444 * [|S ∩ T| = 1])`. -/
def weightAtT {n : Nat} (T S : Subset n) : Int :=
  (if subCard S % 2 = 0 then 1 else -1) *
    ((if interCard S T = 0 then (687 : Int) else 0) -
     (if interCard S T = 1 then (444 : Int) else 0))

/-! ### List & Range Integer Sum Lemmas -/

theorem listSumInt_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    listSumInt (l1 ++ l2) f = listSumInt l1 f + listSumInt l2 f := by
  induction l1 with
  | nil => simp [listSumInt]
  | cons x xs ih => simp only [List.cons_append, listSumInt, ih]; omega

theorem listSumInt_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    listSumInt (l.map g) f = listSumInt l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, listSumInt, ih]

theorem listSumInt_congr {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x, x ∈ l → f x = g x) :
    listSumInt l f = listSumInt l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSumInt]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem listSumInt_add {α : Type} (l : List α) (f g : α → Int) :
    listSumInt l (fun x => f x + g x) = listSumInt l f + listSumInt l g := by
  induction l with
  | nil => simp [listSumInt]
  | cons x xs ih => simp only [listSumInt, ih]; omega

theorem listSumInt_zero {α : Type} (l : List α) :
    listSumInt l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [listSumInt, ih]; omega

theorem listSumInt_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    listSumInt l (fun x => c * f x) = c * listSumInt l f := by
  induction l with
  | nil => simp [listSumInt]
  | cons x xs ih => simp only [listSumInt, ih, Int.mul_add]

theorem listSumInt_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    listSumInt l (fun x => f x * c) = listSumInt l f * c := by
  induction l with
  | nil => simp [listSumInt]
  | cons x xs ih => simp only [listSumInt, ih, Int.add_mul]

theorem listSumInt_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    listSumInt la (fun a => listSumInt lb (fun b => f a b)) =
    listSumInt lb (fun b => listSumInt la (fun a => f a b)) := by
  induction la with
  | nil => simp only [listSumInt, listSumInt_zero]
  | cons a as ih =>
    simp only [listSumInt, ih, listSumInt_add]

theorem listSumInt_le {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x, x ∈ l → f x ≤ g x) :
    listSumInt l f ≤ listSumInt l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [listSumInt]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem listSumInt_filter_indicator {α : Type} (l : List α) (P : α → Bool) :
    listSumInt l (fun x => if P x = true then 1 else 0) = ((l.filter P).length : Int) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSumInt, List.filter]
    cases h : P x <;> simp [ih] <;> omega

theorem rangeSumInt_congr {m : Nat} {f g : Nat → Int} (h : ∀ r, r < m → f r = g r) :
    rangeSumInt m f = rangeSumInt m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [rangeSumInt]
    rw [ih (fun r hr => h r (Nat.lt_succ_of_lt hr)), h k (Nat.lt_succ_self k)]

theorem rangeSumInt_zero (m : Nat) : rangeSumInt m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [rangeSumInt, ih]; omega

theorem rangeSumInt_add (m : Nat) (f g : Nat → Int) :
    rangeSumInt m (fun r => f r + g r) = rangeSumInt m f + rangeSumInt m g := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [rangeSumInt, ih]; omega

theorem rangeSumInt_sub (m : Nat) (f g : Nat → Int) :
    rangeSumInt m (fun r => f r - g r) = rangeSumInt m f - rangeSumInt m g := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [rangeSumInt, ih]; omega

theorem rangeSumInt_mul_left (m : Nat) (c : Int) (f : Nat → Int) :
    rangeSumInt m (fun r => c * f r) = c * rangeSumInt m f := by
  induction m with
  | zero => simp [rangeSumInt]
  | succ k ih => simp only [rangeSumInt, ih, Int.mul_add]

theorem rangeSumInt_natCast (m : Nat) (f : Nat → Nat) :
    rangeSumInt m (fun r => (f r : Int)) = (rangeSum m f : Int) := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [rangeSumInt, rangeSum, ih, Int.natCast_add]

theorem rangeSumInt_listSumInt_swap {α : Type} (m : Nat) (l : List α) (f : Nat → α → Int) :
    rangeSumInt m (fun r => listSumInt l (fun x => f r x)) =
    listSumInt l (fun x => rangeSumInt m (fun r => f r x)) := by
  induction m with
  | zero => simp only [rangeSumInt, listSumInt_zero]
  | succ k ih => simp only [rangeSumInt, ih, listSumInt_add]

/-! ### Properties of `allSubsets`, `emptySub`, `extSub`, `symDiff`, `flipBit` -/

theorem allSubsets_length (n : Nat) : (allSubsets n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [allSubsets, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- Constructive decidable equality on `Subset n = Fin n → Bool`. -/
def subEqAux {n : Nat} : (m : Nat) → m ≤ n → Subset n → Subset n → Bool
  | 0, _, _, _ => true
  | k + 1, h, A, B => (A ⟨k, h⟩ == B ⟨k, h⟩) && subEqAux k (Nat.le_of_lt h) A B

theorem subEqAux_eq_true_iff {n : Nat} (m : Nat) (hm : m ≤ n) (A B : Subset n) :
    subEqAux m hm A B = true ↔ ∀ i : Fin n, i.val < m → A i = B i := by
  induction m with
  | zero =>
    simp [subEqAux]
  | succ k ih =>
    simp only [subEqAux, Bool.and_eq_true, beq_iff_eq, ih (Nat.le_of_lt hm)]
    constructor
    · rintro ⟨hk, hlt⟩ i hi
      by_cases h : i.val < k
      · exact hlt i h
      · have heq : i = ⟨k, hm⟩ := Fin.ext (show i.val = k by omega)
        rw [heq]; exact hk
    · intro hall
      exact ⟨hall ⟨k, hm⟩ (Nat.lt_succ_self k), fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

instance instDecidableEqSubset {n : Nat} : DecidableEq (Subset n) := fun A B =>
  if h : subEqAux n (Nat.le_refl n) A B = true then
    isTrue (funext fun i => (subEqAux_eq_true_iff n (Nat.le_refl n) A B).mp h i i.isLt)
  else
    isFalse fun heq => h ((subEqAux_eq_true_iff n (Nat.le_refl n) A B).mpr (fun i _ => congrFun heq i))

theorem extSub_restSub {n : Nat} (A : Subset (n + 1)) :
    extSub (A ⟨n, Nat.lt_succ_self n⟩) (restSub A) = A := by
  funext i
  unfold extSub restSub
  by_cases h : i.val < n
  · simp [h]
  · have hi_lt := i.isLt
    have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by omega)
    simp [hi]

theorem mem_allSubsets {n : Nat} (A : Subset n) : A ∈ allSubsets n := by
  induction n with
  | zero =>
    have hA : A = emptySub 0 := by funext i; exact False.elim (Nat.not_lt_zero i.val i.isLt)
    rw [hA]; simp [allSubsets]
  | succ k ih =>
    have hmem := ih (restSub A)
    have hre := extSub_restSub A
    rw [← hre]
    unfold allSubsets
    cases A ⟨k, Nat.lt_succ_self k⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem hmem)
    · exact List.mem_append_right _ (List.mem_map_of_mem hmem)

theorem extSub_inj {n : Nat} {b1 b2 : Bool} {A1 A2 : Subset n}
    (h : extSub b1 A1 = extSub b2 A2) : b1 = b2 ∧ A1 = A2 := by
  have hb : b1 = b2 := by
    have h1 := congrFun h ⟨n, Nat.lt_succ_self n⟩
    simp [extSub] at h1
    exact h1
  have hA : A1 = A2 := by
    funext i
    have h1 := congrFun h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    simp [extSub, i.isLt] at h1
    exact h1
  exact ⟨hb, hA⟩

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, heq⟩
    exact hnd.1 (hinj y x heq ▸ hy)

theorem allSubsets_nodup (n : Nat) : (allSubsets n).Nodup := by
  induction n with
  | zero => simp [allSubsets]
  | succ k ih =>
    unfold allSubsets
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_of_inj (fun _ _ h => (extSub_inj h).2) ih
    · exact nodup_map_of_inj (fun _ _ h => (extSub_inj h).2) ih
    · intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨A1, _, rfl⟩
      rcases hy with ⟨A2, _, rfl⟩
      have hb := (extSub_inj hxy).1
      cases hb

theorem allSubsets_head (n : Nat) : ∃ tail, allSubsets n = emptySub n :: tail := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    rcases ih with ⟨t, ht⟩
    have hem : extSub false (emptySub k) = emptySub (k + 1) := by
      funext i; unfold extSub emptySub; by_cases h : i.val < k <;> simp [h]
    refine ⟨t.map (extSub false) ++ (allSubsets k).map (extSub true), ?_⟩
    simp only [allSubsets, ht, List.map_cons, hem, List.cons_append]

theorem interCard_extSub {n : Nat} (bS bA : Bool) (S A : Subset n) :
    interCard (extSub bS S) (extSub bA A) =
    interCard S A + (if (bS && bA) = true then 1 else 0) := by
  unfold interCard subCard rangeCount
  simp only [rangeSum]
  have hcon : rangeSum n (fun r => if (if h : r < n + 1 then interSubset (extSub bS S) (extSub bA A) ⟨r, h⟩ else false) = true then 1 else 0) =
      rangeSum n (fun r => if (if h : r < n then interSubset S A ⟨r, h⟩ else false) = true then 1 else 0) := by
    apply rangeSum_congr
    intro r hr
    have hr1 : r < n + 1 := Nat.lt_succ_of_lt hr
    simp [hr, hr1, interSubset, extSub]
  rw [hcon]
  simp [interSubset, extSub]

theorem chiW_extSub {n : Nat} (bS bA : Bool) (S A : Subset n) :
    chiW (extSub bS S) (extSub bA A) =
    chiW S A * (if (bS && bA) = true then -1 else 1) := by
  unfold chiW
  rw [interCard_extSub]
  cases bS <;> cases bA <;> simp <;> split <;> split <;> omega

theorem chiW_symDiff {n : Nat} (S A B : Subset n) :
    chiW S (symDiff A B) = chiW S A * chiW S B := by
  have hsum : interCard S (symDiff A B) + 2 * interCard S (interSubset A B) =
      interCard S A + interCard S B := by
    unfold interCard subCard rangeCount
    rw [← rangeSum_mul_left, ← rangeSum_add, ← rangeSum_add]
    apply rangeSum_congr
    intro r hr
    by_cases hlt : r < n
    · simp only [hlt, ↓reduceDIte, interSubset, symDiff]
      cases S ⟨r, hlt⟩ <;> cases A ⟨r, hlt⟩ <;> cases B ⟨r, hlt⟩ <;> decide
    · simp [hlt]
  unfold chiW
  have hpar : interCard S (symDiff A B) % 2 = (interCard S A + interCard S B) % 2 := by omega
  rw [hpar]
  split <;> split <;> split <;> omega

theorem symDiff_eq_emptySub_iff {n : Nat} (A B : Subset n) :
    symDiff A B = emptySub n ↔ A = B := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    unfold symDiff emptySub at hi
    cases hA : A i <;> cases hB : B i <;> simp [hA, hB] at hi ⊢
  · intro h
    subst h
    funext i
    unfold symDiff emptySub
    cases A i <;> rfl

/-! ### Walsh–Hadamard Orthogonality and Exact Integer Parseval Identity -/

theorem walsh_orthogonality {n : Nat} (A : Subset n) :
    listSumInt (allSubsets n) (fun S => chiW S A) =
    if A = emptySub n then (2 ^ n : Int) else 0 := by
  induction n with
  | zero =>
    have hA : A = emptySub 0 := by funext i; exact False.elim (Nat.not_lt_zero i.val i.isLt)
    rw [hA]
    simp [allSubsets, listSumInt, chiW, interCard, subCard, rangeCount, rangeSum]
  | succ k ih =>
    have hre := extSub_restSub A
    conv => lhs; rw [← hre]
    simp only [allSubsets, listSumInt_append, listSumInt_map]
    have h0 : listSumInt (allSubsets k) (fun S => chiW (extSub false S) (extSub (A ⟨k, Nat.lt_succ_self k⟩) (restSub A))) =
        listSumInt (allSubsets k) (fun S => chiW S (restSub A)) := by
      apply listSumInt_congr; intro S _
      rw [chiW_extSub]; simp
    have h1 : listSumInt (allSubsets k) (fun S => chiW (extSub true S) (extSub (A ⟨k, Nat.lt_succ_self k⟩) (restSub A))) =
        listSumInt (allSubsets k) (fun S => chiW S (restSub A)) *
          (if A ⟨k, Nat.lt_succ_self k⟩ = true then -1 else 1) := by
      rw [← listSumInt_mul_right]
      apply listSumInt_congr; intro S _
      rw [chiW_extSub]; simp
    rw [h0, h1, ih (restSub A)]
    cases hAk : A ⟨k, Nat.lt_succ_self k⟩
    · have hiff : A = emptySub (k + 1) ↔ restSub A = emptySub k := by
        constructor
        · intro h; funext i; have := congrFun h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩; exact this
        · intro h; funext i
          by_cases hi : i.val < k
          · have := congrFun h ⟨i.val, hi⟩; exact this
          · have hi_lt := i.isLt
            have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i.val = k by omega)
            rw [heq, hAk]; rfl
      by_cases hr : restSub A = emptySub k
      · have hA : A = emptySub (k + 1) := hiff.mpr hr
        simp only [hr, ↓reduceIte]
        simp only [hA, ↓reduceIte]
        have hpow : (2 ^ (k + 1) : Int) = (2 ^ k : Int) + (2 ^ k : Int) := by
          have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
          have hcast : ((2 ^ (k + 1) : Nat) : Int) = ((2 ^ k + 2 ^ k : Nat) : Int) := congrArg Nat.cast this
          simp only [Int.natCast_pow, Int.natCast_add] at hcast
          exact hcast
        simp; omega
      · have hA : A ≠ emptySub (k + 1) := fun h => hr (hiff.mp h)
        simp [hr, hA]
    · have hA : A ≠ emptySub (k + 1) := by
        intro h
        have := congrFun h ⟨k, Nat.lt_succ_self k⟩
        rw [hAk] at this; cases this
      simp [hA]; omega

theorem listSumInt_indicator_eq {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (a : α) (ha : a ∈ l) (c : Int) :
    listSumInt l (fun x => if a = x then c else 0) = c := by
  induction l with
  | nil => cases ha
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hynot, hnd'⟩
    simp only [listSumInt]
    by_cases hay : a = y
    · subst hay
      have hz : listSumInt ys (fun x => if a = x then c else 0) = 0 := by
        have hcon : listSumInt ys (fun x => if a = x then c else 0) = listSumInt ys (fun _ => 0) := by
          apply listSumInt_congr; intro x hx
          have : a ≠ x := fun h => hynot (h ▸ hx)
          simp [this]
        rw [hcon, listSumInt_zero]
      simp [hz]
    · have hmem : a ∈ ys := by
        cases ha with
        | head => exact False.elim (hay rfl)
        | tail _ h => exact h
      simp [hay, ih hnd' hmem]

/-- Exact Integer Parseval Identity: `∑_{S} f̂(S)^2 = 2^n * |F|`. -/
theorem walsh_parseval {n : Nat} (F : Family n) :
    listSumInt (allSubsets n) (fun S => fhat F S * fhat F S) =
    (2 ^ n : Int) * (famCard F : Int) := by
  have hexp : listSumInt (allSubsets n) (fun S => fhat F S * fhat F S) =
      listSumInt (allSubsets n) (fun A =>
        listSumInt (allSubsets n) (fun B =>
          if F A = true then
            (if F B = true then listSumInt (allSubsets n) (fun S => chiW S (symDiff A B)) else 0)
          else 0)) := by
    have h1 : ∀ S, fhat F S * fhat F S =
        listSumInt (allSubsets n) (fun A =>
          listSumInt (allSubsets n) (fun B =>
            if F A = true then (if F B = true then chiW S (symDiff A B) else 0) else 0)) := by
      intro S
      unfold fhat
      rw [← listSumInt_mul_right]
      apply listSumInt_congr; intro A _
      by_cases hFA : F A = true
      · simp only [hFA, ↓reduceIte]
        rw [← listSumInt_mul_left]
        apply listSumInt_congr; intro B _
        by_cases hFB : F B = true
        · simp only [hFB, ↓reduceIte]; exact (chiW_symDiff S A B).symm
        · simp [hFB]
      · simp [hFA, listSumInt_zero]
    rw [listSumInt_congr (fun S _ => h1 S)]
    rw [listSumInt_swap]
    apply listSumInt_congr; intro A _
    rw [listSumInt_swap]
    apply listSumInt_congr; intro B _
    by_cases hFA : F A = true
    · by_cases hFB : F B = true
      · simp [hFA, hFB]
      · simp [hFA, hFB, listSumInt_zero]
    · simp [hFA, listSumInt_zero]
  rw [hexp]
  have hinner : ∀ A, A ∈ allSubsets n →
      listSumInt (allSubsets n) (fun B =>
        if F A = true then
          (if F B = true then listSumInt (allSubsets n) (fun S => chiW S (symDiff A B)) else 0)
        else 0) =
      if F A = true then (2 ^ n : Int) else 0 := by
    intro A hAmem
    by_cases hFA : F A = true
    · simp only [hFA, ↓reduceIte]
      have hcon : listSumInt (allSubsets n) (fun B =>
          if F B = true then listSumInt (allSubsets n) (fun S => chiW S (symDiff A B)) else 0) =
          listSumInt (allSubsets n) (fun B => if A = B then (2 ^ n : Int) else 0) := by
        apply listSumInt_congr; intro B _
        rw [walsh_orthogonality]
        simp only [symDiff_eq_emptySub_iff]
        by_cases hAB : A = B
        · subst hAB; simp [hFA]
        · simp [hAB]
      rw [hcon]
      exact listSumInt_indicator_eq (allSubsets_nodup n) A hAmem (2 ^ n : Int)
    · simp [hFA, listSumInt_zero]
  rw [listSumInt_congr hinner]
  have hmul : listSumInt (allSubsets n) (fun A => if F A = true then (2 ^ n : Int) else 0) =
      (2 ^ n : Int) * listSumInt (allSubsets n) (fun A => if F A = true then 1 else 0) := by
    rw [← listSumInt_mul_left]
    apply listSumInt_congr; intro A _
    by_cases hFA : F A = true <;> simp [hFA]
  rw [hmul, listSumInt_filter_indicator]
  rfl

/-! ### Involution Proof of Support Vanishing `g_r(B) = 0` -/

theorem listSumInt_allSubsets_flipBit {n : Nat} (i0 : Fin n) (f : Subset n → Int) :
    listSumInt (allSubsets n) (fun S => f (flipBit i0 S)) = listSumInt (allSubsets n) f := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i0.val i0.isLt)
  | succ k ih =>
    simp only [allSubsets, listSumInt_append, listSumInt_map]
    by_cases hlt : i0.val < k
    · let i0' : Fin k := ⟨i0.val, hlt⟩
      have hcomm : ∀ b S, flipBit i0 (extSub b S) = extSub b (flipBit i0' S) := by
        intro b S
        funext j
        unfold flipBit extSub
        by_cases hj : j.val < k
        · have hiff : (j = i0) ↔ (⟨j.val, hj⟩ = i0') := by simp [Fin.ext_iff, i0']
          by_cases hji : j = i0
          · subst hji
            simp [hlt, i0']
          · have hji' : (⟨j.val, hj⟩ : Fin k) ≠ i0' := fun h => hji (hiff.mpr h)
            simp [hj, hji, hji']
        · have hne : j ≠ i0 := fun h => hj (h ▸ hlt)
          simp [hj, hne]
      have hf0 : listSumInt (allSubsets k) (fun S => f (flipBit i0 (extSub false S))) =
          listSumInt (allSubsets k) (fun S => f (extSub false S)) := by
        rw [listSumInt_congr (fun S _ => by rw [hcomm false S])]
        exact ih i0' (fun S => f (extSub false S))
      have hf1 : listSumInt (allSubsets k) (fun S => f (flipBit i0 (extSub true S))) =
          listSumInt (allSubsets k) (fun S => f (extSub true S)) := by
        rw [listSumInt_congr (fun S _ => by rw [hcomm true S])]
        exact ih i0' (fun S => f (extSub true S))
      rw [hf0, hf1]
    · have hi0_lt := i0.isLt
      have hi0 : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i0.val = k by omega)
      have hswap : ∀ b S, flipBit i0 (extSub b S) = extSub (!b) S := by
        intro b S
        funext j
        unfold flipBit extSub
        by_cases hj : j.val < k
        · have hne : j ≠ i0 := fun h => by rw [h, hi0] at hj; omega
          simp [hj, hne]
        · have hj_lt := j.isLt
          have heq : j = i0 := Fin.ext (show j.val = i0.val by rw [hi0]; omega)
          have hnot : ¬(i0.val < k) := by rw [hi0]; omega
          simp [heq, hnot]
      have hs0 : listSumInt (allSubsets k) (fun S => f (flipBit i0 (extSub false S))) =
          listSumInt (allSubsets k) (fun S => f (extSub true S)) :=
        listSumInt_congr (fun S _ => by rw [hswap false S]; rfl)
      have hs1 : listSumInt (allSubsets k) (fun S => f (flipBit i0 (extSub true S))) =
          listSumInt (allSubsets k) (fun S => f (extSub false S)) :=
        listSumInt_congr (fun S _ => by rw [hswap true S]; rfl)
      rw [hs0, hs1]
      exact Int.add_comm _ _

theorem interCard_flipBit_of_false {n : Nat} {i0 : Fin n} {S T : Subset n}
    (hT : T i0 = false) :
    interCard (flipBit i0 S) T = interCard S T := by
  unfold interCard subCard rangeCount
  apply rangeSum_congr
  intro r hr
  by_cases hlt : r < n
  · simp only [hlt, ↓reduceDIte, interSubset, flipBit]
    by_cases heq : (⟨r, hlt⟩ : Fin n) = i0
    · rw [heq, hT]; simp
    · simp [heq]
  · simp [hlt]

theorem subCard_flipBit_parity {n : Nat} (i0 : Fin n) (S : Subset n) :
    (subCard (flipBit i0 S) % 2 = 0) ↔ (subCard S % 2 ≠ 0) := by
  have haux : ∀ m, m ≤ n →
      rangeSum m (fun r => if (if h : r < n then flipBit i0 S ⟨r, h⟩ else false) = true then 1 else 0) +
      (if i0.val < m ∧ S i0 = true then 1 else 0) =
      rangeSum m (fun r => if (if h : r < n then S ⟨r, h⟩ else false) = true then 1 else 0) +
      (if i0.val < m ∧ S i0 = false then 1 else 0) := by
    intro m hm
    induction m with
    | zero => simp [rangeSum]
    | succ k ih =>
      have hk : k < n := by omega
      have ih' := ih (by omega)
      simp only [rangeSum]
      by_cases hki : k = i0.val
      · have hfin : (⟨k, hk⟩ : Fin n) = i0 := Fin.ext hki
        have hnotlt : ¬(i0.val < k) := by omega
        have hlt1 : i0.val < k + 1 := by omega
        simp only [hk, ↓reduceDIte, flipBit, hfin, ↓reduceIte, hnotlt, false_and, hlt1, true_and] at ih' ⊢
        cases hS : S i0 <;> simp at ih' ⊢ <;> omega
      · have hfin : (⟨k, hk⟩ : Fin n) ≠ i0 := fun h => hki (congrArg Fin.val h)
        have hiff : (i0.val < k + 1) ↔ (i0.val < k) := by omega
        have hfl : flipBit i0 S ⟨k, hk⟩ = S ⟨k, hk⟩ := by unfold flipBit; simp [hfin]
        simp only [hk, ↓reduceDIte, hiff, hfl]
        omega
  have hmain := haux n (Nat.le_refl n)
  change subCard (flipBit i0 S) + (if i0.val < n ∧ S i0 = true then 1 else 0) =
      subCard S + (if i0.val < n ∧ S i0 = false then 1 else 0) at hmain
  cases hS : S i0 <;> simp [i0.isLt, hS] at hmain <;> omega

/-- Core Fourier support vanishing: if `T i0 = false` and `B i0 = false`, then `g_T(B) = 0`. -/
theorem sum_chiW_weightAtT_eq_zero {n : Nat} {T B : Subset n} {i0 : Fin n}
    (hT : T i0 = false) (hB : B i0 = false) :
    listSumInt (allSubsets n) (fun S => chiW S B * weightAtT T S) = 0 := by
  let f : Subset n → Int := fun S => chiW S B * weightAtT T S
  have hneg : ∀ S, f (flipBit i0 S) = -f S := by
    intro S
    dsimp only [f]
    have hchi : chiW (flipBit i0 S) B = chiW S B := by
      unfold chiW; rw [interCard_flipBit_of_false hB]
    have hwt : weightAtT T (flipBit i0 S) = -weightAtT T S := by
      unfold weightAtT
      rw [interCard_flipBit_of_false hT]
      have hpar := subCard_flipBit_parity i0 S
      by_cases h0 : subCard S % 2 = 0
      · have h1 : subCard (flipBit i0 S) % 2 ≠ 0 := fun h => hpar.mp h h0
        simp [h0, h1]
      · have h1 : subCard (flipBit i0 S) % 2 = 0 := hpar.mpr h0
        simp [h0, h1]
    rw [hchi, hwt, Int.mul_neg]
  have hflip := listSumInt_allSubsets_flipBit i0 f
  have hadd : listSumInt (allSubsets n) f + listSumInt (allSubsets n) f = 0 := by
    calc listSumInt (allSubsets n) f + listSumInt (allSubsets n) f
        = listSumInt (allSubsets n) f + listSumInt (allSubsets n) (fun S => f (flipBit i0 S)) := by rw [hflip]
      _ = listSumInt (allSubsets n) (fun S => f S + f (flipBit i0 S)) := (listSumInt_add _ _ _).symm
      _ = listSumInt (allSubsets n) (fun _ => 0) := by
            apply listSumInt_congr; intro S _; rw [hneg S]; omega
      _ = 0 := listSumInt_zero _
  change listSumInt (allSubsets n) f = 0
  omega
theorem rangeSumInt_weightAtT_eq_weightM (n : Nat) (S : Subset n) :
    rangeSumInt (torusQ n) (fun r => weightAtT (torusSet n r) S) = weightM n S := by
  unfold weightAtT weightM
  rw [rangeSumInt_mul_left, rangeSumInt_sub]
  have h0 : rangeSumInt (torusQ n) (fun r => if interCard S (torusSet n r) = 0 then (687 : Int) else 0) =
      687 * (countN n S 0 : Int) := by
    have hc : rangeSumInt (torusQ n) (fun r => if interCard S (torusSet n r) = 0 then (687 : Int) else 0) =
        rangeSumInt (torusQ n) (fun r => 687 * ((if decide (interCard S (torusSet n r) = 0) = true then 1 else 0 : Nat) : Int)) := by
      apply rangeSumInt_congr; intro r _
      by_cases h : interCard S (torusSet n r) = 0 <;> simp [h]
    rw [hc, rangeSumInt_mul_left, rangeSumInt_natCast]
    rfl
  have h1 : rangeSumInt (torusQ n) (fun r => if interCard S (torusSet n r) = 1 then (444 : Int) else 0) =
      444 * (countN n S 1 : Int) := by
    have hc : rangeSumInt (torusQ n) (fun r => if interCard S (torusSet n r) = 1 then (444 : Int) else 0) =
        rangeSumInt (torusQ n) (fun r => 444 * ((if decide (interCard S (torusSet n r) = 1) = true then 1 else 0 : Nat) : Int)) := by
      apply rangeSumInt_congr; intro r _
      by_cases h : interCard S (torusSet n r) = 1 <;> simp [h]
    rw [hc, rangeSumInt_mul_left, rangeSumInt_natCast]
    rfl
  rw [h0, h1]

/-- Exact empty-subset weight `weightM n (emptySub n) = 687 * torusQ n`. -/
theorem weightM_emptySub (n : Nat) :
    weightM n (emptySub n) = 687 * (torusQ n : Int) := by
  have hsc : subCard (emptySub n) = 0 := by
    unfold subCard rangeCount emptySub
    have : rangeSum n (fun r => if (if h : r < n then false else false) = true then 1 else 0) =
        rangeSum n (fun _ => 0) := by
      apply rangeSum_congr; intro r hr; simp [hr]
    rw [this, rangeSum_const, Nat.mul_zero]
  have hic : ∀ r, interCard (emptySub n) (torusSet n r) = 0 := by
    intro r
    have hle := interCard_le_subCard (emptySub n) (torusSet n r)
    omega
  have hN0 : countN n (emptySub n) 0 = torusQ n := by
    unfold countN rangeCount
    have : rangeSum (torusQ n) (fun r => if decide (interCard (emptySub n) (torusSet n r) = 0) = true then 1 else 0) =
        rangeSum (torusQ n) (fun _ => 1) := by
      apply rangeSum_congr; intro r _; simp [hic r]
    rw [this, rangeSum_const, Nat.mul_one]
  have hN1 : countN n (emptySub n) 1 = 0 := by
    unfold countN rangeCount
    have : rangeSum (torusQ n) (fun r => if decide (interCard (emptySub n) (torusSet n r) = 1) = true then 1 else 0) =
        rangeSum (torusQ n) (fun _ => 0) := by
      apply rangeSum_congr; intro r _; simp [hic r]
    rw [this, rangeSum_const, Nat.mul_zero]
  unfold weightM
  rw [hsc, hN0, hN1]
  simp

/-- Exact empty-subset Walsh coefficient `f̂(∅) = |F|`. -/
theorem fhat_emptySub {n : Nat} (F : Family n) :
    fhat F (emptySub n) = (famCard F : Int) := by
  unfold fhat famCard
  have hcon : listSumInt (allSubsets n) (fun A => if F A = true then chiW (emptySub n) A else 0) =
      listSumInt (allSubsets n) (fun A => if F A = true then 1 else 0) := by
    apply listSumInt_congr; intro A _
    have hsc : subCard (emptySub n) = 0 := by
      unfold subCard rangeCount emptySub
      have : rangeSum n (fun r => if (if h : r < n then false else false) = true then 1 else 0) =
          rangeSum n (fun _ => 0) := by
        apply rangeSum_congr; intro r hr; simp [hr]
      rw [this, rangeSum_const, Nat.mul_zero]
    have hic : interCard (emptySub n) A = 0 := by
      have := interCard_le_subCard (emptySub n) A; omega
    unfold chiW; simp [hic]
  rw [hcon, listSumInt_filter_indicator]

/-- Exact Parseval-vanishing identity for any sum-intersecting family `F`:
    `∑_S f̂(S)^2 * M(S) = 0`. -/
theorem sum_fhat_sq_weightM_eq_zero {n : Nat} {F : Family n} (hF : IsSumIntersecting F) :
    listSumInt (allSubsets n) (fun S => fhat F S * fhat F S * weightM n S) = 0 := by
  have hvanish : ∀ A B, F A = true → F B = true → ∀ r,
      listSumInt (allSubsets n) (fun S => chiW S (symDiff A B) * weightAtT (torusSet n r) S) = 0 := by
    intro A B hFA hFB r
    rcases hF A B hFA hFB with ⟨i, j, k, hAi, hBi, hAj, hBj, hAk, hBk, hsum⟩
    have hsf := torusSet_isSumFree n r i j k
    have hex : ∃ u : Fin n, torusSet n r u = false ∧ symDiff A B u = false := by
      by_cases hi : torusSet n r i = true
      · by_cases hj : torusSet n r j = true
        · by_cases hk : torusSet n r k = true
          · exact False.elim (hsf hi hj hk hsum)
          · have hkf : torusSet n r k = false := by cases h : torusSet n r k <;> simp_all
            exact ⟨k, hkf, by unfold symDiff; simp [hAk, hBk]⟩
        · have hjf : torusSet n r j = false := by cases h : torusSet n r j <;> simp_all
          exact ⟨j, hjf, by unfold symDiff; simp [hAj, hBj]⟩
      · have hif : torusSet n r i = false := by cases h : torusSet n r i <;> simp_all
        exact ⟨i, hif, by unfold symDiff; simp [hAi, hBi]⟩
    rcases hex with ⟨u, hTu, hBu⟩
    exact sum_chiW_weightAtT_eq_zero hTu hBu
  have h0 : listSumInt (allSubsets n) (fun A =>
      listSumInt (allSubsets n) (fun B =>
        rangeSumInt (torusQ n) (fun r =>
          if F A = true then
            (if F B = true then
              listSumInt (allSubsets n) (fun S => chiW S (symDiff A B) * weightAtT (torusSet n r) S)
            else 0)
          else 0))) = 0 := by
    have h1 : ∀ A, A ∈ allSubsets n →
        listSumInt (allSubsets n) (fun B =>
          rangeSumInt (torusQ n) (fun r =>
            if F A = true then
              (if F B = true then
                listSumInt (allSubsets n) (fun S => chiW S (symDiff A B) * weightAtT (torusSet n r) S)
              else 0)
            else 0)) = 0 := by
      intro A _
      have h2 : ∀ B, B ∈ allSubsets n →
          rangeSumInt (torusQ n) (fun r =>
            if F A = true then
              (if F B = true then
                listSumInt (allSubsets n) (fun S => chiW S (symDiff A B) * weightAtT (torusSet n r) S)
              else 0)
            else 0) = 0 := by
        intro B _
        by_cases hFA : F A = true
        · by_cases hFB : F B = true
          · simp only [hFA, hFB, ↓reduceIte]
            rw [rangeSumInt_congr (fun r _ => hvanish A B hFA hFB r), rangeSumInt_zero]
          · simp [hFA, hFB, rangeSumInt_zero]
        · simp [hFA, rangeSumInt_zero]
      rw [listSumInt_congr h2, listSumInt_zero]
    rw [listSumInt_congr h1, listSumInt_zero]
  -- Swap sums to match `∑_S f̂(S)^2 * weightM n S`
  have hswap : listSumInt (allSubsets n) (fun S => fhat F S * fhat F S * weightM n S) =
      listSumInt (allSubsets n) (fun A =>
        listSumInt (allSubsets n) (fun B =>
          rangeSumInt (torusQ n) (fun r =>
            if F A = true then
              (if F B = true then
                listSumInt (allSubsets n) (fun S => chiW S (symDiff A B) * weightAtT (torusSet n r) S)
              else 0)
            else 0))) := by
    have hstep1 : listSumInt (allSubsets n) (fun S => fhat F S * fhat F S * weightM n S) =
        listSumInt (allSubsets n) (fun S =>
          listSumInt (allSubsets n) (fun A =>
            listSumInt (allSubsets n) (fun B =>
              rangeSumInt (torusQ n) (fun r =>
                if F A = true then
                  (if F B = true then chiW S (symDiff A B) * weightAtT (torusSet n r) S else 0)
                else 0)))) := by
      apply listSumInt_congr; intro S _
      rw [← rangeSumInt_weightAtT_eq_weightM n S]
      unfold fhat
      rw [← listSumInt_mul_right, ← listSumInt_mul_right]
      apply listSumInt_congr; intro A _
      by_cases hFA : F A = true
      · simp only [hFA, ↓reduceIte]
        rw [← listSumInt_mul_left, ← listSumInt_mul_right]
        apply listSumInt_congr; intro B _
        by_cases hFB : F B = true
        · simp only [hFB, ↓reduceIte]
          rw [← rangeSumInt_mul_left]
          apply rangeSumInt_congr; intro r _
          rw [chiW_symDiff]
        · simp [hFB, rangeSumInt_zero]
      · simp [hFA]
        have : listSumInt (allSubsets n) (fun _ => rangeSumInt (torusQ n) (fun _ => (0 : Int))) = 0 := by
          rw [listSumInt_congr (fun _ _ => rangeSumInt_zero _), listSumInt_zero]
        exact this.symm
    rw [hstep1, listSumInt_swap]
    apply listSumInt_congr; intro A _
    rw [listSumInt_swap]
    apply listSumInt_congr; intro B _
    rw [← rangeSumInt_listSumInt_swap]
    apply rangeSumInt_congr; intro r _
    by_cases hFA : F A = true
    · by_cases hFB : F B = true
      · simp [hFA, hFB]
      · simp [hFA, hFB, listSumInt_zero]
    · simp [hFA, listSumInt_zero]
  rw [hswap, h0]

/-- **Main Theorem (Improved Berger–Mani Bound, `arXiv:2304.14167`):**
    For every `n : Nat` and every sum-intersecting family `F` of subsets of `{1, ..., n}`,
    `997 * famCard F ≤ 310 * 2^n` (i.e. `|F| ≤ (310/997) * 2^n ≈ 0.3109328 * 2^n`,
    strictly improving the published `8/25 = 0.32 * 2^n` record of Berger–Mani 2024). -/
theorem sum_intersecting_bound (n : Nat) (F : Family n) (hF : IsSumIntersecting F) :
    997 * famCard F ≤ 310 * 2 ^ n := by
  let Q := torusQ n
  have hQ : (0 : Int) < (Q : Int) := by exact_mod_cast torusQ_pos n
  have hzero := sum_fhat_sq_weightM_eq_zero hF
  have hpars := walsh_parseval F
  rcases allSubsets_head n with ⟨tail, hhead⟩
  rw [hhead] at hzero hpars
  simp only [listSumInt, fhat_emptySub, weightM_emptySub] at hzero hpars
  have htail_ge : listSumInt tail (fun S => fhat F S * fhat F S * (-310 * (Q : Int))) ≤
      listSumInt tail (fun S => fhat F S * fhat F S * weightM n S) := by
    apply listSumInt_le; intro S _
    have hsq : (0 : Int) ≤ fhat F S * fhat F S := by
      by_cases h : 0 ≤ fhat F S
      · exact Int.mul_nonneg h h
      · have hneg : 0 ≤ -fhat F S := by omega
        have := Int.mul_nonneg hneg hneg
        rw [Int.neg_mul_neg] at this
        exact this
    have hM : -310 * (Q : Int) ≤ weightM n S := weightM_ge_neg_310_Q n S
    exact Int.mul_le_mul_of_nonneg_left hM hsq
  rw [listSumInt_mul_right] at htail_ge
  have htail_sum : listSumInt tail (fun S => fhat F S * fhat F S) =
      (2 ^ n : Int) * (famCard F : Int) - (famCard F : Int) * (famCard F : Int) := by
    omega
  rw [htail_sum] at htail_ge
  change (famCard F : Int) * (famCard F : Int) * (687 * (Q : Int)) +
      listSumInt tail (fun S => fhat F S * fhat F S * weightM n S) = 0 at hzero
  have hineq : (famCard F : Int) * (famCard F : Int) * (687 * (Q : Int)) +
      ((2 ^ n : Int) * (famCard F : Int) - (famCard F : Int) * (famCard F : Int)) * (-310 * (Q : Int)) ≤ 0 := by
    omega
  have hfact : (Q : Int) * (famCard F : Int) * (997 * (famCard F : Int) - 310 * (2 ^ n : Int)) =
      (famCard F : Int) * (famCard F : Int) * (687 * (Q : Int)) +
      ((2 ^ n : Int) * (famCard F : Int) - (famCard F : Int) * (famCard F : Int)) * (-310 * (Q : Int)) := by
    have h1 : (Q : Int) * (famCard F : Int) * (997 * (famCard F : Int)) =
        (famCard F : Int) * (famCard F : Int) * (687 * (Q : Int)) +
        (famCard F : Int) * (famCard F : Int) * (310 * (Q : Int)) := by
      have : (997 : Int) = 687 + 310 := rfl
      rw [this, Int.add_mul, Int.mul_add]
      have ha : (Q : Int) * (famCard F : Int) * (687 * (famCard F : Int)) =
          (famCard F : Int) * (famCard F : Int) * (687 * (Q : Int)) := by ac_rfl
      have hb : (Q : Int) * (famCard F : Int) * (310 * (famCard F : Int)) =
          (famCard F : Int) * (famCard F : Int) * (310 * (Q : Int)) := by ac_rfl
      omega
    have h2 : (Q : Int) * (famCard F : Int) * (310 * (2 ^ n : Int)) =
        (2 ^ n : Int) * (famCard F : Int) * (310 * (Q : Int)) := by ac_rfl
    have hneg : (-310 : Int) * (Q : Int) = -(310 * (Q : Int)) := by omega
    rw [hneg, Int.mul_sub, h1, h2, Int.mul_neg, Int.sub_mul]
    omega
  have hprod_le : (Q : Int) * (famCard F : Int) * (997 * (famCard F : Int) - 310 * (2 ^ n : Int)) ≤ 0 := by
    omega
  by_cases hF0 : famCard F = 0
  · rw [hF0]; omega
  · have hFpos : (0 : Int) < (famCard F : Int) := by exact_mod_cast Nat.pos_of_ne_zero hF0
    have hQFpos : (0 : Int) < (Q : Int) * (famCard F : Int) := Int.mul_pos hQ hFpos
    have hlin : 997 * (famCard F : Int) - 310 * (2 ^ n : Int) ≤ 0 := by
      by_cases hgt : 0 < 997 * (famCard F : Int) - 310 * (2 ^ n : Int)
      · have := Int.mul_pos hQFpos hgt; omega
      · omega
    have hcast : ((997 * famCard F : Nat) : Int) ≤ ((310 * 2 ^ n : Nat) : Int) := by
      simp only [Int.natCast_mul, Int.natCast_pow]
      change 997 * (famCard F : Int) ≤ 310 * (2 ^ n : Int)
      omega
    exact Int.ofNat_le.mp hcast

/-- Strict improvement over Berger–Mani (2024)'s `8/25 = 0.32`:
    `310 / 997 < 8 / 25` (`7750 < 7976`), and whenever `F` is nonempty, `25 * |F| < 8 * 2^n`. -/
theorem sum_intersecting_strictly_beats_berger_mani (n : Nat) (F : Family n) (hF : IsSumIntersecting F) :
    997 * famCard F ≤ 310 * 2 ^ n ∧ 25 * 310 < 8 * 997 ∧ (0 < famCard F → 25 * famCard F < 8 * 2 ^ n) := by
  have hb := sum_intersecting_bound n F hF
  refine ⟨hb, by decide, ?_⟩
  intro hpos
  have h1 : 25 * (997 * famCard F) ≤ 25 * (310 * 2 ^ n) := Nat.mul_le_mul_left 25 hb
  have h2 : 25 * (310 * 2 ^ n) < 8 * (997 * 2 ^ n) := by
    have hpow : 0 < 2 ^ n := Nat.pow_pos (by decide)
    have h3 : (25 * 310) * 2 ^ n < (8 * 997) * 2 ^ n := Nat.mul_lt_mul_of_pos_right (by decide) hpow
    have ha : 25 * (310 * 2 ^ n) = (25 * 310) * 2 ^ n := by ac_rfl
    have hb' : 8 * (997 * 2 ^ n) = (8 * 997) * 2 ^ n := by ac_rfl
    omega
  have h3 : 997 * (25 * famCard F) < 997 * (8 * 2 ^ n) := by
    have ha : 997 * (25 * famCard F) = 25 * (997 * famCard F) := by ac_rfl
    have hb' : 997 * (8 * 2 ^ n) = 8 * (997 * 2 ^ n) := by ac_rfl
    omega
  exact Nat.lt_of_mul_lt_mul_left h3

#print axioms torusSet_isSumFree
#print axioms three_mul_sum_interCard
#print axioms two_mul_Nk_le_N0
#print axioms Nk_sub_one_le_k_mul_N0
#print axioms N1_le_16_mul_N0_of_card_four
#print axioms nine_mul_pairCount_eq
#print axioms weightM_ge_neg_310_Q
#print axioms walsh_parseval
#print axioms sum_fhat_sq_weightM_eq_zero
#print axioms sum_intersecting_bound
#print axioms sum_intersecting_strictly_beats_berger_mani

end SumIntersectingBounds
