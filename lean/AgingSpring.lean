/-
The last swing of an aging pendulum: the statements verified by machine.

This file compiles with Lean and Mathlib v4.37.1 and contains no `sorry`. The `#print axioms` lines at
the end list only `propext`, `Classical.choice` and `Quot.sound`. The mathematics is explained in
`paper/last-swing.pdf`; theorem numbers below refer to it.

* `no_closed_form`       Theorem 6.1: if `u' / u` lies in an algebraically closed differential field `F`
                         containing all constants, and `u` is transcendental over `F`, then
                         `x'' + u² x = 0` has no nonzero solution in any Liouvillian tower over `F(u)`.
* `renormalised_force`   the identity behind Theorem 2.1, for an arbitrary force
  (`renormalised`        is the case of the spring)
* `painleve_obstruction` Theorem 4.1(i): the running index measures the obstruction to integrability
* `terminal_velocity`    the formula `v∞ = x'(0) B(0) - x(0) B'(0)` of Theorem 3.3(ii)
* `aging_generates`      the Lie algebra argument in the proof of Theorem 7.1
* `solvable_partner`     Remark 3.6 for `p = 1`: a damped spring for which the WKB phase is exact

Not in this file: that `exp(-ε t^p / 2)` is transcendental over the closure of `ℂ(t, t^p)`, the passage
to Galois groups, the asymptotic laws, and the theorems on geometry and chaos. Those proofs are in the paper.
-/
import Mathlib
open Polynomial
noncomputable section
namespace AgingSpring

section basics
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- coefficientwise derivation on `F[X]` -/
def cD (d : Derivation ℤ F F) : Derivation ℤ F[X] F[X] :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs

@[simp] lemma cD_coeff (d : Derivation ℤ F F) (p : F[X]) (i : ℕ) :
    (cD d p).coeff i = d (p.coeff i) := rfl

lemma cD_X (d : Derivation ℤ F F) : cD d (X : F[X]) = 0 := by
  ext i; rw [cD_coeff, coeff_X]; split_ifs <;> simp

lemma cD_C (d : Derivation ℤ F F) (c : F) : cD d (C c) = C (d c) := by
  ext i; rw [cD_coeff, coeff_C, coeff_C]; split_ifs <;> simp

lemma D_aeval' {d : Derivation ℤ F F} {D : Derivation ℤ E E}
    (hd : ∀ c, D (algebraMap F E c) = algebraMap F E (d c)) (v : E) (p : F[X]) :
    D (aeval v p) = aeval v (cD d p) + aeval v (derivative p) * D v := by
  induction p using Polynomial.induction_on with
  | C a => simp [cD_C, hd]
  | add p q hp hq =>
      rw [map_add, map_add, hp, hq, map_add (cD d), derivative_add, map_add, map_add]; ring
  | monomial n a h =>
      have e : (C a * X ^ (n+1) : F[X]) = (C a * X ^ n) * X := by ring
      have h2 : cD d (C a * X ^ n * X) = cD d (C a * X ^ n) * X := by
        rw [(cD d).leibniz, cD_X, smul_zero, zero_add, smul_eq_mul, mul_comm]
      have h3 : derivative (C a * X ^ n * X) = derivative (C a * X ^ n) * X + C a * X ^ n := by
        rw [derivative_mul, derivative_X, mul_one]
      rw [e, h2, h3, map_mul (aeval v) (C a * X ^ n) X, D.leibniz, h,
        map_add (aeval v) (derivative (C a * X ^ n) * X) (C a * X ^ n),
        map_mul (aeval v) (cD d (C a * X ^ n)) X,
        map_mul (aeval v) (derivative (C a * X ^ n)) X, aeval_X]
      simp only [smul_eq_mul]
      ring

lemma D_aeval {d : Derivation ℤ F F} {D : Derivation ℤ E E}
    (hd : ∀ c, D (algebraMap F E c) = algebraMap F E (d c)) {v : E} {T : F[X]}
    (hv : D v = aeval v T) (p : F[X]) :
    D (aeval v p) = aeval v (cD d p + derivative p * T) := by
  rw [D_aeval' hd, hv, map_add, map_mul]

/-- `x` is a rational function of `v` over `F`, regular at `v = a` with value `c`. -/
def Val (v : E) (a : F) (x : E) (c : F) : Prop :=
  ∃ P S : F[X], S.eval a ≠ 0 ∧ x * aeval v S = aeval v P ∧ c * S.eval a = P.eval a

variable {v : E} {a : F} {x y : E} {c c' : F}

lemma Val.congr (h : Val v a x c) (hx : x = y) (hc : c = c') : Val v a y c' := by
  subst hx; subst hc; exact h

lemma Val.const (v : E) (a c : F) : Val v a (algebraMap F E c) c :=
  ⟨C c, 1, by simp, by simp, by simp⟩

lemma Val.poly (v : E) (a : F) (p : F[X]) : Val v a (aeval v p) (p.eval a) :=
  ⟨p, 1, by simp, by simp, by simp⟩

lemma Val.var (v : E) (a : F) : Val v a v a := by simpa using Val.poly v a X

lemma Val.mul (h : Val v a x c) (h' : Val v a y c') : Val v a (x * y) (c * c') := by
  obtain ⟨P, S, h1, h2, h3⟩ := h
  obtain ⟨P', S', h1', h2', h3'⟩ := h'
  refine ⟨P * P', S * S', by simp [h1, h1'], ?_, ?_⟩
  · rw [map_mul, map_mul, ← h2, ← h2']; ring
  · rw [eval_mul, eval_mul, ← h3, ← h3']; ring

lemma Val.add (h : Val v a x c) (h' : Val v a y c') : Val v a (x + y) (c + c') := by
  obtain ⟨P, S, h1, h2, h3⟩ := h
  obtain ⟨P', S', h1', h2', h3'⟩ := h'
  refine ⟨P * S' + P' * S, S * S', by simp [h1, h1'], ?_, ?_⟩
  · rw [map_mul, map_add, map_mul, map_mul, ← h2, ← h2']; ring
  · rw [eval_mul, eval_add, eval_mul, eval_mul, ← h3, ← h3']; ring

lemma Val.cmul (k : F) (h : Val v a x c) : Val v a (algebraMap F E k * x) (k * c) :=
  (Val.const v a k).mul h

lemma Val.neg (h : Val v a x c) : Val v a (-x) (-c) :=
  (h.cmul (-1)).congr (by simp) (by simp)

lemma Val.sub (h : Val v a x c) (h' : Val v a y c') : Val v a (x - y) (c - c') :=
  (h.add h'.neg).congr (by ring) (by ring)

lemma Val.pow (h : Val v a x c) (n : ℕ) : Val v a (x ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using Val.const v a 1
  | succ n ih => simpa [pow_succ] using ih.mul h

lemma aeval_ne (hv : Transcendental F v) {p : F[X]} (hp : p ≠ 0) : aeval v p ≠ 0 :=
  fun h => hv ⟨p, hp, h⟩

lemma ne_of_eval {p : F[X]} (h : p.eval a ≠ 0) : p ≠ 0 := by
  rintro rfl; simp at h

lemma Val.uniq (hv : Transcendental F v) (h : Val v a x c) (h' : Val v a x c') : c = c' := by
  obtain ⟨P, S, h1, h2, h3⟩ := h
  obtain ⟨P', S', h1', h2', h3'⟩ := h'
  have : P * S' = P' * S := by
    by_contra hne
    apply aeval_ne hv (sub_ne_zero.2 hne)
    rw [map_sub, map_mul, map_mul, ← h2, ← h2']; ring
  have e := congrArg (eval a) this
  rw [eval_mul, eval_mul, ← h3, ← h3'] at e
  have : (c - c') * (S.eval a * S'.eval a) = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero h1 h1')

lemma Val.inv (hv : Transcendental F v) (h : Val v a x c) (hc : c ≠ 0) :
    Val v a x⁻¹ c⁻¹ := by
  obtain ⟨P, S, h1, h2, h3⟩ := h
  have hP : P.eval a ≠ 0 := by rw [← h3]; exact mul_ne_zero hc h1
  have hS' := aeval_ne hv (ne_of_eval h1)
  have hP' := aeval_ne hv (ne_of_eval hP)
  have hx : x ≠ 0 := by rintro rfl; rw [zero_mul] at h2; exact hP' h2.symm
  refine ⟨S, P, hP, ?_, ?_⟩
  · rw [← h2]; field_simp
  · rw [← h3]; field_simp

lemma Val.ne_zero (hv : Transcendental F v) (h : Val v a x c) (hc : c ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hc (h.uniq hv ((Val.const v a 0).congr (by simp) rfl))

/-- derivative of a regular function is regular -/
lemma Val.Dex {d : Derivation ℤ F F} {D : Derivation ℤ E E}
    (hd : ∀ c, D (algebraMap F E c) = algebraMap F E (d c)) {T : F[X]}
    (hT : D v = aeval v T) (h : Val v a x c) : ∃ c', Val v a (D x) c' := by
  obtain ⟨P, S, h1, h2, h3⟩ := h
  have e := congrArg D h2
  rw [Derivation.leibniz, D_aeval hd hT, D_aeval hd hT] at e
  simp only [smul_eq_mul] at e
  set S1 := cD d S + derivative S * T
  set P1 := cD d P + derivative P * T
  refine ⟨(P1 * S - P * S1).eval a / (S * S).eval a, P1 * S - P * S1, S * S,
    by simp [h1], ?_, ?_⟩
  · rw [map_mul, map_sub, map_mul, map_mul, ← h2, ← e]; ring
  · rw [div_mul_cancel₀]; simp [h1]

/-- at a `D`-invariant point `v = 0`, evaluation commutes with the derivations -/
lemma Val.D0 (hv : Transcendental F v) {d : Derivation ℤ F F} {D : Derivation ℤ E E}
    (hd : ∀ c, D (algebraMap F E c) = algebraMap F E (d c)) {H : F[X]}
    (hT : D v = v * aeval v H) (h : Val v 0 x c) : Val v 0 (D x) (d c) := by
  obtain ⟨P, S, h1, h2, h3⟩ := h
  have hT' : D v = aeval v (X * H) := by simp [hT]
  have e := congrArg D h2
  rw [Derivation.leibniz, D_aeval hd hT', D_aeval hd hT'] at e
  simp only [smul_eq_mul] at e
  have k : ∀ p : F[X], (cD d p + derivative p * (X * H)).eval 0 = d (p.eval 0) := by
    intro p; simp [← coeff_zero_eq_eval_zero]
  have e3 := congrArg d h3
  rw [Derivation.leibniz, ← k S, ← k P] at e3
  simp only [smul_eq_mul] at e3
  set S1 := cD d S + derivative S * (X * H)
  set P1 := cD d P + derivative P * (X * H)
  refine ⟨P1 * S - P * S1, S * S, by simp [h1], ?_, ?_⟩
  · rw [map_mul, map_sub, map_mul, map_mul, ← h2, ← e]; ring
  · rw [eval_mul, eval_sub, eval_mul, eval_mul, ← h3, ← e3]; ring

/-- `x` lies in `F(v)` -/
def Rat' (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E] (v x : E) : Prop :=
  ∃ P S : F[X], S ≠ 0 ∧ x * aeval v S = aeval v P

/-- regular, or a genuine pole -/
lemma reg_or_pole (hv : Transcendental F v) (a : F) (hx : Rat' F v x) :
    (∃ c, Val v a x c) ∨
    ∃ m : ℕ, ∃ c, 1 ≤ m ∧ c ≠ 0 ∧ Val v a ((v - algebraMap F E a) ^ m * x) c := by
  obtain ⟨P, S, hS, h⟩ := hx
  by_cases hP : P = 0
  · left; refine ⟨0, (Val.const v a 0).congr ?_ rfl⟩
    subst hP
    rw [map_zero] at h ⊢
    exact ((mul_eq_zero.1 h).resolve_right (aeval_ne hv hS)).symm
  obtain ⟨P1, hP1, hP2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP a
  obtain ⟨S1, hS1, hS2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd S hS a
  rw [dvd_iff_isRoot, IsRoot.def] at hP2 hS2
  set k := rootMultiplicity a P
  set m := rootMultiplicity a S
  set q := v - algebraMap F E a with hq
  have hqv : aeval v (X - C a) = q := by simp [hq]
  have hq0 : q ≠ 0 := by rw [← hqv]; exact aeval_ne hv (X_sub_C_ne_zero a)
  rw [hP1, hS1, map_mul, map_mul, map_pow, map_pow, hqv] at h
  rcases le_or_gt m k with hmk | hmk
  · left
    refine ⟨((X - C a) ^ (k - m) * P1).eval a / S1.eval a, (X - C a) ^ (k - m) * P1, S1, hS2, ?_,
      div_mul_cancel₀ _ hS2⟩
    rw [map_mul, map_pow, hqv]
    apply mul_left_cancel₀ (pow_ne_zero m hq0)
    have hk : q ^ k = q ^ m * q ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' hmk]
    rw [hk] at h
    linear_combination h
  · right
    refine ⟨m - k, P1.eval a / S1.eval a, by omega, div_ne_zero hP2 hS2, P1, S1, hS2, ?_,
      div_mul_cancel₀ _ hS2⟩
    apply mul_left_cancel₀ (pow_ne_zero k hq0)
    rw [← h]
    have : q ^ m = q ^ k * q ^ (m - k) := by rw [← pow_add, Nat.add_sub_cancel' hmk.le]
    rw [this]; ring

end basics


section recursion
variable {K : Type*} [Field K]

lemma coeff_R_succ (d : Derivation ℤ K K) (P : K[X]) (r n e₁ : K) (i : ℕ) :
    (cD d P + derivative P * (C r - X ^ 2) - P * (C e₁ - C n * X)).coeff (i+1)
      = d (P.coeff (i+1)) + P.coeff (i+2) * (i+2) * r - P.coeff i * i - P.coeff (i+1) * e₁
        + n * P.coeff i := by
  have h1 : (derivative P * X ^ 2).coeff (i+1) = P.coeff i * i := by
    rw [pow_two, ← mul_assoc, coeff_mul_X]
    cases i with
    | zero => simp
    | succ k => rw [coeff_mul_X, coeff_derivative]; push_cast; ring
  have h2 : (P * (C n * X)).coeff (i+1) = n * P.coeff i := by
    rw [← mul_assoc, coeff_mul_X, coeff_mul_C]; ring
  rw [mul_sub, mul_sub, coeff_sub, coeff_add, coeff_sub, coeff_sub, h1, h2, coeff_mul_C,
    coeff_mul_C, coeff_derivative, cD_coeff]
  push_cast; ring

lemma coeff_R_zero (d : Derivation ℤ K K) (P : K[X]) (r n e₁ : K) :
    (cD d P + derivative P * (C r - X ^ 2) - P * (C e₁ - C n * X)).coeff 0
      = d (P.coeff 0) + P.coeff 1 * r - P.coeff 0 * e₁ := by
  have h1 : (derivative P * X ^ 2).coeff 0 = 0 := by simp [mul_coeff_zero]
  have h2 : (P * (C n * X)).coeff 0 = 0 := by simp [mul_coeff_zero]
  rw [mul_sub, mul_sub, coeff_sub, coeff_add, coeff_sub, coeff_sub, h1, h2, coeff_mul_C,
    coeff_mul_C, coeff_derivative, cD_coeff]
  push_cast; ring

/-- Kovacic's recursion for the symmetric functions of the conjugates of a solution of
`w' + w² = r`. -/
def Rec (d : Derivation ℤ K K) (r : K) (N : ℕ) (e : ℕ → K) : Prop :=
  e 0 = 1 ∧ (∀ j : ℕ, j + 1 ≤ N →
    ((j:K) + 2) * e (j+2) = e 1 * e (j+1) - d (e (j+1)) - r * ((N:K) - j) * e j) ∧ e (N+1) = 0

variable {E : Type*} [Field E] [Algebra K E]

lemma minpoly_identity {d : Derivation ℤ K K} {D : Derivation ℤ E E}
    (hd : ∀ c, D (algebraMap K E c) = algebraMap K E (d c)) {w : E} {r : K}
    (hint : IsIntegral K w) (hw : D w + w ^ 2 = algebraMap K E r) :
    cD d (minpoly K w) + derivative (minpoly K w) * (C r - X ^ 2)
      - minpoly K w * (C ((minpoly K w).coeff ((minpoly K w).natDegree - 1))
          - C ((minpoly K w).natDegree : K) * X) = 0 := by
  set P := minpoly K w with hP
  set N := P.natDegree with hN
  have hmon : P.Monic := minpoly.monic hint
  have hNpos : 0 < N := minpoly.natDegree_pos hint
  have hdvd : P ∣ cD d P + derivative P * (C r - X ^ 2) := by
    apply minpoly.dvd
    have hT : D w = aeval w (C r - X ^ 2) := by
      rw [map_sub, aeval_C, ← hw]; simp
    rw [← D_aeval hd hT, hP, minpoly.aeval, map_zero]
  have hdvd2 := dvd_sub hdvd (dvd_mul_right P (C (P.coeff (N - 1)) - C (N : K) * X))
  by_contra hne
  have hle := natDegree_le_of_dvd hdvd2 hne
  apply hne
  rw [← leadingCoeff_eq_zero, leadingCoeff]
  obtain ⟨k, hk⟩ : ∃ k, natDegree (cD d P + derivative P * (C r - X ^ 2)
      - P * (C (P.coeff (N - 1)) - C (N : K) * X)) = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (lt_of_lt_of_le hNpos hle)).symm⟩
  rw [hk] at hle ⊢
  rw [coeff_R_succ]
  have hz : ∀ i, N < i → P.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt hi
  have hone : P.coeff N = 1 := hmon.coeff_natDegree
  rcases Nat.lt_or_ge N (k+1) with h | h
  · rw [hz (k+1) h, hz (k+2) (by omega)]
    rcases Nat.lt_or_ge N k with h' | h'
    · rw [hz k h']; simp
    · have : k = N := by omega
      subst this; rw [hone]; simp
  · have hNk : N = k + 1 := le_antisymm hle h
    rw [hz (k+2) (by omega)]
    rw [← hNk, hone, show N - 1 = k by omega]
    rw [hNk]; push_cast; simp; ring

lemma rec_of_minpoly {d : Derivation ℤ K K} {D : Derivation ℤ E E}
    (hd : ∀ c, D (algebraMap K E c) = algebraMap K E (d c)) {w : E} {r : K}
    (hint : IsIntegral K w) (hw : D w + w ^ 2 = algebraMap K E r) :
    ∃ e : ℕ → K, Rec d r (minpoly K w).natDegree e ∧
      e 1 = (minpoly K w).coeff ((minpoly K w).natDegree - 1) := by
  have hI := minpoly_identity hd hint hw
  have hNpos : 0 < (minpoly K w).natDegree := minpoly.natDegree_pos hint
  have hone : (minpoly K w).coeff (minpoly K w).natDegree = 1 :=
    (minpoly.monic hint).coeff_natDegree
  generalize (minpoly K w) = P at *
  generalize hN : P.natDegree = N at *
  refine ⟨fun j => if j ≤ N then P.coeff (N - j) else 0, ⟨by simp [hone], ?_, by simp⟩,
    by simp [Nat.succ_le_of_lt hNpos]⟩
  intro j hj
  have h1 : (1:ℕ) ≤ N := hNpos
  simp only [ite_eq_left hj, ite_eq_left h1, ite_eq_left (show j ≤ N by omega)]
  rcases Nat.lt_or_ge (j+1) N with h | h
  · obtain ⟨i, rfl⟩ : ∃ i, N = i + j + 2 := ⟨N - j - 2, by omega⟩
    have hc := congrArg (fun q : K[X] => q.coeff (i+1)) hI
    simp only [coeff_R_succ, coeff_zero] at hc
    rw [ite_eq_left (by omega)]
    rw [show i + j + 2 - (j+2) = i by omega, show i + j + 2 - (j+1) = i + 1 by omega,
      show i + j + 2 - j = i + 2 by omega]
    push_cast at hc ⊢
    linear_combination hc
  · have hN' : N = j + 1 := by omega
    subst hN'
    have hc := congrArg (fun q : K[X] => q.coeff 0) hI
    simp only [coeff_R_zero, coeff_zero] at hc
    rw [ite_eq_right (by omega)]
    rw [show j + 1 - (j+1) = 0 by omega, show j + 1 - j = 1 by omega]
    push_cast at hc ⊢
    linear_combination hc

lemma Rec.map {d : Derivation ℤ K K} {D : Derivation ℤ E E}
    (hd : ∀ c, D (algebraMap K E c) = algebraMap K E (d c)) {r : K} {N : ℕ} {e : ℕ → K}
    (h : Rec d r N e) : Rec D (algebraMap K E r) N (fun j => algebraMap K E (e j)) := by
  refine ⟨by simp [h.1], fun j hj => ?_, by simp [h.2.2]⟩
  have := congrArg (algebraMap K E) (h.2.1 j hj)
  simp only [map_mul, map_add, map_sub, map_natCast, map_ofNat, ← hd] at this
  exact this

/-- over an algebraically closed field the recursion produces an honest solution -/
lemma root_of_rec [IsAlgClosed K] [CharZero K] {d : Derivation ℤ K K} {r : K} {N : ℕ}
    (hN : 1 ≤ N) {s : ℕ → K} (h : Rec d r N s) : ∃ a, d a + a ^ 2 = r := by
  classical
  set P : K[X] := ∑ i ∈ Finset.range (N+1), C (s (N - i)) * X ^ i with hPdef
  have hc : ∀ i, P.coeff i = if i ≤ N then s (N - i) else 0 := by
    intro i
    rw [hPdef, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Nat.lt_succ_iff]
  have hz : ∀ i, N < i → P.coeff i = 0 := fun i hi => by rw [hc, ite_eq_right (by omega)]
  have hone : P.coeff N = 1 := by rw [hc, ite_eq_left le_rfl, Nat.sub_self, h.1]
  have hI : cD d P + derivative P * (C r - X ^ 2) - P * (C (s 1) - C (N : K) * X) = 0 := by
    ext i
    rw [coeff_zero]
    cases i with
    | zero =>
      rw [coeff_R_zero, hc 0, hc 1, ite_eq_left (Nat.zero_le _), ite_eq_left hN, Nat.sub_zero]
      have := h.2.1 (N-1) (by omega)
      rw [show N - 1 + 2 = N + 1 by omega, show N - 1 + 1 = N by omega, h.2.2,
        Nat.cast_sub hN] at this
      push_cast at this
      linear_combination this
    | succ i =>
      rw [coeff_R_succ]
      rcases Nat.lt_or_ge N (i+1) with h1 | h1
      · rw [hz (i+1) h1, hz (i+2) (by omega)]
        rcases Nat.lt_or_ge N i with h' | h'
        · rw [hz i h']; simp
        · have : i = N := by omega
          subst this; rw [hone]; simp
      · rcases Nat.lt_or_ge N (i+2) with h2 | h2
        · have hNi : N = i + 1 := by omega
          rw [hz (i+2) h2, ← hNi, hone, hc i, ite_eq_left (by omega), show N - i = 1 by omega, hNi]
          push_cast; simp; ring
        · obtain ⟨j, rfl⟩ : ∃ j, N = i + j + 2 := ⟨N - i - 2, by omega⟩
          have := h.2.1 j (by omega)
          rw [hc (i+1), hc (i+2), hc i, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
            show i + j + 2 - (i+1) = j + 1 by omega, show i + j + 2 - (i+2) = j by omega,
            show i + j + 2 - i = j + 2 by omega]
          push_cast at this ⊢
          linear_combination this
  have hP0 : P ≠ 0 := by intro h0; rw [h0] at hone; simp at hone
  have hdeg : P.degree ≠ 0 := by
    have h1 : N ≤ P.natDegree := le_natDegree_of_ne_zero (by rw [hone]; exact one_ne_zero)
    intro h0
    have := natDegree_eq_zero_iff_degree_le_zero.2 (le_of_eq h0)
    omega
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P hdeg
  obtain ⟨S, hS1, hS2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 a
  rw [dvd_iff_isRoot, IsRoot.def] at hS2
  have hm : 0 < rootMultiplicity a P := (rootMultiplicity_pos hP0).2 ha
  obtain ⟨k, hk⟩ : ∃ k, rootMultiplicity a P = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  rw [hk] at hS1
  refine ⟨a, ?_⟩
  have e1 : cD d ((X - C a) ^ (k+1) * S) =
      (X - C a) ^ k * (((k:K[X])+1) * S * (- C (d a)) + (X - C a) * cD d S) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, map_sub, cD_X, cD_C]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast; ring
  have e2 : derivative ((X - C a) ^ (k+1) * S) =
      (X - C a) ^ k * (((k:K[X])+1) * S + (X - C a) * derivative S) := by
    rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C]
    simp only [Nat.add_sub_cancel, map_natCast]
    push_cast; ring
  rw [hS1, e1, e2] at hI
  have hI2 : (X - C a) ^ k * ((((k:K[X])+1) * S * (- C (d a)) + (X - C a) * cD d S)
      + (((k:K[X])+1) * S + (X - C a) * derivative S) * (C r - X ^ 2)
      - (X - C a) * S * (C (s 1) - C (N : K) * X)) = 0 := by
    rw [← hI]; ring
  have hI3 := (mul_eq_zero.1 hI2).resolve_left (pow_ne_zero k (X_sub_C_ne_zero a))
  have hI4 := congrArg (eval a) hI3
  simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_C, eval_X, eval_pow, eval_one,
    eval_natCast, eval_zero, sub_self, zero_mul, add_zero, sub_zero] at hI4
  have hk1 : ((k:K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have : ((k:K) + 1) * S.eval a * (r - a ^ 2 - d a) = 0 := by linear_combination hI4
  have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero hk1 hS2)
  linear_combination -this

end recursion

section descent
variable {F E : Type*} [Field F] [Field E] [CharZero F] [CharZero E] [Algebra F E]
variable {d : Derivation ℤ F F} {D : Derivation ℤ E E}

lemma D_pow (D : Derivation ℤ E E) (z : E) (n : ℕ) : D (z ^ (n+1)) = (n+1) * z ^ n * D z := by
  rw [Derivation.leibniz_pow]; simp [mul_assoc]

/-- `v^n x` differentiated, for `v' = v h` -/
lemma D_vpow {v h : E} (hT : D v = v * h) (n : ℕ) (x : E) :
    D (v ^ n * x) = v ^ n * D x + n * h * (v ^ n * x) := by
  cases n with
  | zero => simp
  | succ n => rw [Derivation.leibniz, D_pow, hT]; simp only [smul_eq_mul]; push_cast; ring

lemma algebraMap_inv_mul_cancel_nat (F : Type*) {E : Type*} [Field F] [Field E] [CharZero F]
    [Algebra F E] (n : ℕ) (x : E) :
    algebraMap F E (((n:F)+1)⁻¹) * (((n:E)+1) * x) = x := by
  have h : ((n:F)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h' : ((n:E)+1) = algebraMap F E ((n:F)+1) := by simp
  rw [h', ← mul_assoc, ← map_mul, inv_mul_cancel₀ h, map_one, one_mul]

/-- A place where `v = 0`, `v' = v·H(v)`: the recursion can be evaluated there. -/
lemma desc_core {v : E} (hv : Transcendental F v)
    (hd : ∀ c, D (algebraMap F E c) = algebraMap F E (d c)) {H : F[X]}
    (hT : D v = v * aeval v H) {r : E} {r₀ : F} (hr : Val v (0:F) r r₀) {N : ℕ} (hN : 1 ≤ N)
    {e : ℕ → E} (h : Rec D r N e) (hrat : Rat' F v (e 1)) :
    ∃ s : ℕ → F, Rec d r₀ N s ∧ Val v (0:F) (e 1) (s 1) := by
  obtain ⟨h0, hrec, hend⟩ := h
  have hv0 : Val v (0:F) v 0 := Val.var v (0:F)
  have hH : Val v (0:F) (aeval v H) (H.eval 0) := Val.poly v (0:F) H
  have hstep : ∀ j : ℕ, j + 1 ≤ N → e (j+2) = algebraMap F E ((((j+1:ℕ):F)+1)⁻¹) *
      (e 1 * e (j+1) - D (e (j+1)) - r * ((N:E) - j) * e j) := by
    intro j hj
    rw [← hrec j hj]
    have h2 : ((j:E)+2) = (((j+1:ℕ):E)+1) := by push_cast; ring
    rw [h2]
    exact (algebraMap_inv_mul_cancel_nat F (j+1) (e (j+2))).symm
  rcases reg_or_pole hv 0 hrat with ⟨c, hc⟩ | ⟨m, c, hm, hc0, hc⟩
  · have hreg : ∀ j, j ≤ N → (∃ c : F, Val v (0:F) (e j) c) ∧ ∃ c : F, Val v (0:F) (e (j+1)) c := by
      intro j
      induction j with
      | zero => intro _; exact ⟨⟨1, (Val.const v (0:F) 1).congr (by simp [h0]) rfl⟩, ⟨c, hc⟩⟩
      | succ j ih =>
        intro hj
        obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩ := ih (by omega)
        refine ⟨⟨c2, h2⟩, ?_⟩
        rw [hstep j hj]
        exact ⟨_, ((((hc.mul h2).sub (h2.D0 hv hd hT)).sub
          ((hr.mul ((Val.const v (0:F) ((N:F) - j)).congr (y := (N:E) - j) (by simp) rfl)).mul
            h1)).cmul _)⟩
    have hreg' : ∀ j, j ≤ N + 1 → ∃ c : F, Val v (0:F) (e j) c := by
      intro j hj
      rcases Nat.lt_or_ge j (N+1) with h' | h'
      · exact (hreg j (by omega)).1
      · have : j = N + 1 := by omega
        subst this; exact (hreg N le_rfl).2
    choose! s hs using hreg'
    refine ⟨s, ⟨?_, ?_, ?_⟩, hs 1 (by omega)⟩
    · exact (hs 0 (by omega)).uniq hv ((Val.const v (0:F) 1).congr (by simp [h0]) rfl)
    · intro j hj
      have L := (hs (j+2) (by omega)).cmul ((j:F)+2)
      have R := ((((hs 1 (by omega)).mul (hs (j+1) (by omega))).sub
        ((hs (j+1) (by omega)).D0 hv hd hT)).sub
          ((hr.mul ((Val.const v (0:F) ((N:F) - j)).congr (y := (N:E) - j) (by simp) rfl)).mul
            (hs j (by omega))))
      rw [← hrec j hj] at R
      exact (L.congr (by rw [map_add, map_natCast, map_ofNat]) rfl).uniq hv R
    · exact (hs (N+1) le_rfl).uniq hv ((Val.const v (0:F) 0).congr (by simp [hend]) rfl)
  · exfalso
    have hc' : Val v (0:F) (v ^ m * e 1) c := hc.congr (by simp) rfl
    have hz : (0:F) ^ m = 0 := zero_pow (by omega)
    have key : ∀ j, j ≤ N → (∃ c : F, c ≠ 0 ∧ Val v (0:F) (v ^ (m*j) * e j) c) ∧
        ∃ c : F, c ≠ 0 ∧ Val v (0:F) (v ^ (m*(j+1)) * e (j+1)) c := by
      intro j
      induction j with
      | zero =>
        intro _
        exact ⟨⟨1, one_ne_zero, (Val.const v (0:F) 1).congr (by simp [h0]) rfl⟩,
          ⟨c, hc0, hc'.congr (by simp) rfl⟩⟩
      | succ j ih =>
        intro hj
        obtain ⟨⟨c1, h10, h1⟩, ⟨c2, h20, h2⟩⟩ := ih (by omega)
        refine ⟨⟨c2, h20, h2⟩, ⟨(((j+1:ℕ):F)+1)⁻¹ * (c * c2), ?_, ?_⟩⟩
        · exact mul_ne_zero (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero (j+1)))
            (mul_ne_zero hc0 h20)
        · have V := ((((hc'.mul h2).sub ((hv0.pow m).mul ((h2.D0 hv hd hT).sub
            ((hH.mul h2).cmul ((m*(j+1):ℕ):F))))).sub
            ((hr.mul (((hv0.pow m).pow 2).mul h1)).cmul ((N:F) - j))).cmul
              ((((j+1:ℕ):F)+1)⁻¹))
          refine V.congr ?_ ?_
          · rw [show j + 1 + 1 = j + 2 from rfl, hstep j hj, D_vpow hT]
            simp only [map_natCast, map_sub]
            push_cast; ring
          · rw [hz]; ring
    obtain ⟨c1, h1, h2⟩ := (key N le_rfl).2
    exact (h2.ne_zero hv h1) (by rw [hend, mul_zero])

/-- restriction of a derivation to a stable subfield -/
def resD (D : Derivation ℤ E E) (K : IntermediateField F E) (h : ∀ x ∈ K, D x ∈ K) :
    Derivation ℤ K K :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun x => (⟨D x, h x x.2⟩ : K)
      map_zero' := by apply Subtype.ext; simp
      map_add' := by intro x y; apply Subtype.ext; simp })
    (by intro a b; apply Subtype.ext; simp [Derivation.leibniz])

lemma resD_coe (K : IntermediateField F E) (h : ∀ x ∈ K, D x ∈ K) (x : K) :
    D (algebraMap K E x) = algebraMap K E (resD D K h x) := rfl

open IntermediateField in
lemma aeval_mem (v : E) (p : F[X]) : aeval v p ∈ F⟮v⟯ :=
  (mem_adjoin_simple_iff F _).2 ⟨p, 1, by simp⟩

open IntermediateField in
lemma adjoin_stable (hd : ∀ c, D (algebraMap F E c) = algebraMap F E (d c)) {v : E} {T : F[X]}
    (hv : D v = aeval v T) : ∀ x ∈ F⟮v⟯, D x ∈ F⟮v⟯ := by
  intro x hx
  obtain ⟨P, S, rfl⟩ := (mem_adjoin_simple_iff F _).1 hx
  by_cases hS : aeval v S = 0
  · rw [hS, div_zero, map_zero]; exact zero_mem _
  have e : D (aeval v P / aeval v S) =
      (D (aeval v P) - aeval v P / aeval v S * D (aeval v S)) / aeval v S := by
    have h1 : aeval v P / aeval v S * aeval v S = aeval v P := div_mul_cancel₀ _ hS
    have h2 := congrArg D h1
    rw [Derivation.leibniz] at h2
    simp only [smul_eq_mul] at h2
    rw [eq_div_iff hS, ← h2]; ring
  rw [e, D_aeval hd hv, D_aeval hd hv]
  exact div_mem (sub_mem (aeval_mem v _) (mul_mem hx (aeval_mem v _))) (aeval_mem v _)

open IntermediateField in
lemma rat_of_mem {v x : E} (hx : x ∈ F⟮v⟯) : Rat' F v x := by
  obtain ⟨P, S, rfl⟩ := (mem_adjoin_simple_iff F _).1 hx
  by_cases hS : aeval v S = 0
  · exact ⟨0, 1, one_ne_zero, by simp [hS]⟩
  · exact ⟨P, S, by rintro rfl; simp at hS, div_mul_cancel₀ _ hS⟩

open IntermediateField in
/-- **Descent.** A Riccati solution algebraic over `F(v)` pushes down to one in `F`. -/
theorem descent [IsAlgClosed F] {v : E} (hv : Transcendental F v)
    (hd : ∀ c, D (algebraMap F E c) = algebraMap F E (d c)) {H : F[X]}
    (hT : D v = v * aeval v H) {r₀ : F} {w : E} (hw : IsAlgebraic F⟮v⟯ w)
    (hR : D w + w ^ 2 = algebraMap F E r₀) : ∃ a : F, d a + a ^ 2 = r₀ := by
  have hst := adjoin_stable (D := D) hd (v := v) (T := X * H) (by simp [hT])
  haveI : CharZero F⟮v⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮v⟯).injective
  obtain ⟨e, he, -⟩ := rec_of_minpoly (d := resD D F⟮v⟯ hst) (resD_coe _ hst)
    (r := algebraMap F F⟮v⟯ r₀) hw.isIntegral (by rw [hR]; rfl)
  have hN : 1 ≤ (minpoly F⟮v⟯ w).natDegree := minpoly.natDegree_pos hw.isIntegral
  have he' := he.map (D := D) (resD_coe _ hst)
  obtain ⟨s, hs, -⟩ := desc_core hv hd hT (r₀ := r₀) ((Val.const v 0 r₀).congr rfl rfl) hN he'
    (rat_of_mem (e 1).2)
  exact root_of_rec hN hs

end descent


section base
variable {F E : Type*} [Field F] [Field E] [CharZero F] [CharZero E] [Algebra F E]
variable {d : Derivation ℤ F F} {D : Derivation ℤ E E}

lemma D_pow_mul (D : Derivation ℤ E E) (z : E) (n : ℕ) : D (z ^ n) * z = n * z ^ n * D z := by
  cases n with
  | zero => simp
  | succ n => rw [D_pow]; push_cast; ring

/-- no element of `F` can grow like a positive rational power of `u` -/
lemma no_exp (hconst : ∀ x : E, D x = 0 → ∃ c : F, algebraMap F E c = x)
    (hd : ∀ c, D (algebraMap F E c) = algebraMap F E (d c)) {u : E} {b : F}
    (hu : Transcendental F u) (hDu : D u = algebraMap F E b * u) {x : F} (hx : x ≠ 0)
    {p q : ℕ} (hp : 0 < p) (h : (q:F) * d x = (p:F) * b * x) : False := by
  have hu0 : u ≠ 0 := by rintro rfl; exact hu isAlgebraic_zero
  have hz0 : algebraMap F E x ≠ 0 := by simpa using hx
  set z := algebraMap F E x with hz
  have hz' : (q:E) * D z = p * algebraMap F E b * z := by
    have h' := congrArg (algebraMap F E) h
    simp only [map_mul, map_natCast] at h'
    rw [hz, hd]; exact h'
  have e1 : z ^ q / u ^ p * u ^ p = z ^ q := div_mul_cancel₀ _ (pow_ne_zero _ hu0)
  set y := z ^ q / u ^ p with hy
  have e2 := congrArg D e1
  rw [Derivation.leibniz] at e2
  simp only [smul_eq_mul] at e2
  have e3 := D_pow_mul D z q
  have e4 := D_pow_mul D u p
  rw [hDu] at e4
  have e5 : D (u ^ p) = p * algebraMap F E b * u ^ p := by
    apply mul_right_cancel₀ hu0; rw [e4]; ring
  have e6 : D (z ^ q) = p * algebraMap F E b * z ^ q := by
    apply mul_right_cancel₀ hz0; rw [e3]; linear_combination z ^ q * hz'
  rw [e5, e6, ← e1] at e2
  have e7 : u ^ p * D y = 0 := by linear_combination e2
  obtain ⟨c, hc⟩ := hconst y ((mul_eq_zero.1 e7).resolve_left (pow_ne_zero _ hu0))
  apply hu
  refine ⟨C c * X ^ p - C (x ^ q), ?_, ?_⟩
  · intro h0
    have h1 : (C c * X ^ p - C (x ^ q) : F[X]).coeff 0 = -(x ^ q) := by
      rw [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C_zero, ite_eq_right hp.ne, mul_zero,
        zero_sub]
    rw [h0, coeff_zero] at h1
    exact pow_ne_zero q hx (neg_eq_zero.1 h1.symm)
  · simp only [map_sub, map_mul, aeval_C, map_pow, aeval_X]
    rw [hc, ← hz, e1, sub_self]

lemma no_exp_rat (hconst : ∀ x : E, D x = 0 → ∃ c : F, algebraMap F E c = x)
    (hd : ∀ c, D (algebraMap F E c) = algebraMap F E (d c)) {u : E} {b : F}
    (hu : Transcendental F u) (hDu : D u = algebraMap F E b * u) {x : F} (hx : x ≠ 0)
    {R : ℚ} (hR : 0 < R) (h : d x = (R:F) * b * x) : False := by
  have hn : 0 < R.num := Rat.num_pos.2 hR
  refine no_exp hconst hd hu hDu hx (p := R.num.toNat) (q := R.den) (by omega) ?_
  have h1 : ((R.num.toNat : ℕ) : F) = (R.num : F) := by
    have : ((R.num.toNat : ℕ) : ℤ) = R.num := Int.toNat_of_nonneg hn.le
    exact_mod_cast congrArg (Int.cast : ℤ → F) this
  have h2 : (R.den : F) * (R : F) = (R.num : F) := by
    exact_mod_cast congrArg (Rat.cast : ℚ → F) (Rat.den_mul_eq_num R)
  rw [h1, h, ← h2]; ring

lemma d_rat (d : Derivation ℤ F F) (q : ℚ) : d (q:F) = 0 := by
  have h2 : (q.den : F) * (q : F) = (q.num : F) := by
    exact_mod_cast congrArg (Rat.cast : ℚ → F) (Rat.den_mul_eq_num q)
  have h3 := congrArg d h2
  rw [Derivation.leibniz, Derivation.map_natCast, Derivation.map_intCast] at h3
  simp only [smul_eq_mul, mul_zero, add_zero] at h3
  exact (mul_eq_zero.1 h3).resolve_left (by exact_mod_cast q.den_nz)

lemma Val.nat_sub (v : E) (a : F) (N j : ℕ) : Val v a ((N:E) - j) ((N:F) - j) :=
  (Val.const v a ((N:F) - j)).congr (by simp) rfl

/-- (A) `g` has no zero at a point `a ≠ 0`. -/
lemma no_zero_away (hd : ∀ c, D (algebraMap F E c) = algebraMap F E (d c)) {u : E} {b : F}
    (hu : Transcendental F u) (hDu : D u = algebraMap F E b * u) {N : ℕ} (hN : 1 ≤ N)
    {e : ℕ → E} (h : Rec D (-u^2) N e) {M : ℕ} (hM : 0 < M) {g : E}
    (hg : D g = M * e 1 * g) {a : F} (hκ : b * a - d a ≠ 0) {m : ℕ} (hm : 1 ≤ m) {y : E} {c : F}
    (hgy : g = (u - algebraMap F E a) ^ m * y) (hy : Val u a y c) (hc : c ≠ 0) : False := by
  obtain ⟨h0, hrec, hend⟩ := h
  have hT : D u = aeval u (C b * X) := by simp [hDu]
  set π := u - algebraMap F E a with hπ
  have hπv : Val u a π 0 := ((Val.var u a).sub (Val.const u a a)).congr rfl (sub_self a)
  have hDπ : Val u a (D π) (b * a - d a) := by
    refine (((Val.var u a).cmul b).sub (Val.const u a (d a))).congr ?_ rfl
    rw [hπ, map_sub, hDu, hd]
  set κ := b * a - d a with hκd
  have hπ0 : π ≠ 0 := by
    intro h1
    apply hu
    refine ⟨X - C a, X_sub_C_ne_zero a, ?_⟩
    simpa [hπ] using h1
  have hy0 : y ≠ 0 := hy.ne_zero hu hc
  obtain ⟨c', hy'⟩ := hy.Dex hd hT
  have hME : (M:E) ≠ 0 := by exact_mod_cast hM.ne'
  have hMF : (M:F) ≠ 0 := by exact_mod_cast hM.ne'
  have hDg : (M:E) * (π * e 1) * y = m * D π * y + π * D y := by
    rw [hgy, Derivation.leibniz] at hg
    simp only [smul_eq_mul] at hg
    have h1 := D_pow_mul D π m
    apply mul_left_cancel₀ (pow_ne_zero m hπ0)
    linear_combination (-π) * hg + y * h1
  have hπe : Val u a (π * e 1) (((m:ℚ)/M : ℚ) * κ) := by
    have V := (((((hDπ.cmul (m:F)).mul hy).add (hπv.mul hy')).mul (hy.inv hu hc)).cmul (M:F)⁻¹)
    refine V.congr ?_ ?_
    · simp only [map_natCast, map_inv₀]
      rw [show (M:E)⁻¹ * (((m:E) * D π * y + π * D y) * y⁻¹)
        = (M:E)⁻¹ * ((M:E) * (π * e 1) * y) * y⁻¹ by rw [hDg]; ring]
      field_simp
    · push_cast; field_simp; ring
  set ρ : ℚ := (m:ℚ)/M with hρ
  have hρ0 : 0 < ρ := div_pos (by exact_mod_cast hm) (by exact_mod_cast hM)
  have key : ∀ j, j ≤ N → (∃ q : ℚ, 0 < q ∧ Val u a (π ^ j * e j) (q * κ ^ j)) ∧
      ∃ q : ℚ, 0 < q ∧ Val u a (π ^ (j+1) * e (j+1)) (q * κ ^ (j+1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨⟨1, one_pos, (Val.const u a 1).congr (by simp [h0]) (by simp)⟩,
        ⟨ρ, hρ0, hπe.congr (by simp) (by simp)⟩⟩
    | succ j ih =>
      intro hj
      obtain ⟨⟨q1, h10, h1⟩, ⟨q2, h20, h2⟩⟩ := ih (by omega)
      refine ⟨⟨q2, h20, h2⟩, ⟨((((j+1:ℕ):ℚ)+1)⁻¹ * ((ρ + (j+1)) * q2)), by positivity, ?_⟩⟩
      obtain ⟨c2, h2'⟩ := h2.Dex hd hT
      have V := (((hπe.mul h2).sub ((hπv.mul h2').sub
        ((hDπ.mul h2).cmul ((j+1:ℕ):F)))).add
        ((((Val.var u a).pow 2).mul (Val.nat_sub u a N j)).mul ((hπv.pow 2).mul h1))).cmul
          ((((j+1:ℕ):F)+1)⁻¹)
      refine V.congr ?_ ?_
      · have hl : π * D (π ^ (j+1) * e (j+1)) =
            (j+1) * D π * (π ^ (j+1) * e (j+1)) + π ^ (j+2) * D (e (j+1)) := by
          rw [Derivation.leibniz, D_pow]; simp only [smul_eq_mul]; ring
        have hz := algebraMap_inv_mul_cancel_nat F (j+1) (π ^ (j+2) * e (j+2))
        rw [show j + 1 + 1 = j + 2 from rfl, ← hz]
        congr 1
        rw [hl]
        have := hrec j hj
        simp only [map_natCast]
        push_cast
        linear_combination (-π^(j+2)) * this
      · push_cast; ring
  obtain ⟨q, hq, hV⟩ := (key N le_rfl).2
  refine hV.ne_zero hu (mul_ne_zero ?_ (pow_ne_zero _ hκ)) (by rw [hend, mul_zero])
  exact_mod_cast hq.ne'

/-- (B) `g` has no zero at `u = 0`. -/
lemma no_zero_origin (hconst : ∀ x : E, D x = 0 → ∃ c : F, algebraMap F E c = x)
    (hd : ∀ c, D (algebraMap F E c) = algebraMap F E (d c)) {u : E} {b : F}
    (hu : Transcendental F u) (hDu : D u = algebraMap F E b * u) {N : ℕ} (hN : 1 ≤ N)
    {e : ℕ → E} (h : Rec D (-u^2) N e) (hrat : Rat' F u (e 1)) {M : ℕ} (hM : 0 < M) {g : E}
    (hg : D g = M * e 1 * g) {m : ℕ} (hm : 1 ≤ m) {y : E} {c : F}
    (hgy : g = u ^ m * y) (hy : Val u 0 y c) (hc : c ≠ 0) : False := by
  have hT : D u = u * aeval u (C b) := by rw [hDu, aeval_C]; ring
  have hr : Val u (0:F) (-u^2) 0 := ((Val.var u 0).pow 2).neg.congr rfl (by simp)
  obtain ⟨s, ⟨s0, srec, send⟩, hs⟩ := desc_core hu hd hT hr hN h hrat
  have hu0 : u ≠ 0 := by rintro rfl; exact hu isAlgebraic_zero
  have hs1 : (M:F) * s 1 * c = m * b * c + d c := by
    have hy' := hy.D0 hu hd hT
    have L := (hs.cmul (M:F)).mul hy
    refine (L.congr ?_ rfl).uniq hu ((hy.cmul ((m:F) * b)).add hy')
    apply mul_left_cancel₀ (pow_ne_zero m hu0)
    have := D_vpow (D := D) (h := algebraMap F E b) (by rw [hDu]; ring) m y
    rw [← hgy, hg, hgy] at this
    simp only [map_natCast, map_mul]
    linear_combination this
  classical
  have hex : ∃ k, s (k+1) = 0 := ⟨N, send⟩
  set k := Nat.find hex with hk
  have hk0 : s (k+1) = 0 := Nat.find_spec hex
  have hkN : k ≤ N := Nat.find_min' hex send
  have hsk : s k ≠ 0 ∧ d (s k) = s 1 * s k := by
    cases hk' : k with
    | zero => rw [hk'] at hk0; rw [s0, hk0]; simp
    | succ i =>
      refine ⟨Nat.find_min hex (m := i) (by omega), ?_⟩
      have := srec i (by omega)
      rw [show i + 2 = k + 1 by omega, hk0] at this
      linear_combination this
  have hx0 : s k ^ M / c ≠ 0 := div_ne_zero (pow_ne_zero _ hsk.1) hc
  refine no_exp hconst hd hu hDu hx0 (p := m) (q := 1) (by omega) ?_
  have e1 : s k ^ M / c * c = s k ^ M := div_mul_cancel₀ _ hc
  have e2 := congrArg d e1
  have e3 := D_pow_mul d (s k) M
  rw [Derivation.leibniz] at e2
  simp only [smul_eq_mul] at e2
  set x := s k ^ M / c
  rw [hsk.2] at e3
  have e4 : d (s k ^ M) = M * s 1 * s k ^ M := by
    apply mul_right_cancel₀ hsk.1; rw [e3]; ring
  rw [e4, ← e1] at e2
  apply mul_right_cancel₀ hc
  push_cast
  linear_combination e2 + x * hs1

/-- (C) `g` cannot be the reciprocal of a polynomial in `u`. -/
lemma no_reciprocal (hconst : ∀ x : E, D x = 0 → ∃ c : F, algebraMap F E c = x)
    (hd : ∀ c, D (algebraMap F E c) = algebraMap F E (d c)) {u : E} {b : F}
    (hu : Transcendental F u) (hDu : D u = algebraMap F E b * u) {N : ℕ} (hN : 2 ≤ N)
    {e : ℕ → E} (h : Rec D (-u^2) N e) {M : ℕ} (hM : 0 < M) {g : E}
    (hg : D g = M * e 1 * g) {S : F[X]} (hS : S.Monic) {p₀ : F} (hp₀ : p₀ ≠ 0)
    (hgS : g * aeval u S = algebraMap F E p₀) : False := by
  obtain ⟨h0, hrec, hend⟩ := h
  have hu0 : u ≠ 0 := by rintro rfl; exact hu isAlgebraic_zero
  set v := u⁻¹ with hvdef
  have huv : v * u = 1 := inv_mul_cancel₀ hu0
  have hv : Transcendental F v := fun h1 => hu (by simpa [hvdef] using h1.inv)
  have hv0 : v ≠ 0 := inv_ne_zero hu0
  have hDv : D v = v * algebraMap F E (-b) := by
    have h1 := congrArg D huv
    rw [Derivation.leibniz, hDu, Derivation.map_one_eq_zero] at h1
    simp only [smul_eq_mul] at h1
    apply mul_right_cancel₀ hu0
    rw [map_neg]
    linear_combination h1
  have hT : D v = v * aeval v (C (-b)) := by rw [hDv, aeval_C]
  have hSu : aeval u S ≠ 0 := aeval_ne hu hS.ne_zero
  have hMF : (M:F) ≠ 0 := by exact_mod_cast hM.ne'
  have hME : (M:E) ≠ 0 := by exact_mod_cast hM.ne'
  have hVv : Val v (0:F) v 0 := Val.var v 0
  set n := S.natDegree with hn
  -- `y = v^n S(u)` is regular with value 1
  have hy : Val v 0 (v ^ n * aeval u S) (1:F) := by
    refine ⟨S.reverse, 1, by simp, ?_, ?_⟩
    · rw [map_one, mul_one, aeval_eq_sum_range, Finset.mul_sum, ← hn]
      have hrev : aeval v S.reverse = ∑ i ∈ Finset.range (n+1), S.coeff i • v ^ (n - i) := by
        rw [aeval_eq_sum_range' (lt_of_le_of_lt (reverse_natDegree_le S) (Nat.lt_succ_self _)),
          ← Finset.sum_range_reflect]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [coeff_reverse, ← hn, revAt_le (by omega)]
        congr 2 <;> omega
      rw [hrev]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [mul_smul_comm]
      congr 1
      have : v ^ n = v ^ (n - i) * v ^ i := by rw [← pow_add]; congr 1; omega
      rw [this, mul_assoc, ← mul_pow, huv, one_pow, mul_one]
    · have h1 : S.reverse.eval 0 = 1 := by
        rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hS.leadingCoeff]
      rw [h1]; simp
  set y := v ^ n * aeval u S with hydef
  have hy0 : y ≠ 0 := hy.ne_zero hv one_ne_zero
  have hy' : Val v 0 (D y) (0:F) := (hy.D0 hv hd hT).congr rfl (by simp)
  set β : F := (M:F)⁻¹ * (d p₀ / p₀ - n * b) with hβ
  have hp₀E : algebraMap F E p₀ ≠ 0 := by simpa using hp₀
  have hg0 : g ≠ 0 := by rintro rfl; rw [zero_mul] at hgS; exact hp₀E hgS.symm
  have he1 : Val v 0 (e 1) β := by
    have V := (((Val.const v 0 (d p₀ / p₀ - n * b)).sub (hy'.mul (hy.inv hv one_ne_zero))).cmul
      (M:F)⁻¹)
    refine V.congr ?_ (by rw [hβ]; ring)
    have h1 := congrArg D hgS
    rw [Derivation.leibniz, hg, hd] at h1
    simp only [smul_eq_mul] at h1
    have h2 := D_vpow (D := D) hDv n (aeval u S)
    rw [← hydef] at h2
    have h3 : D (aeval u S) * y = (D y + n * algebraMap F E b * y) * aeval u S := by
      rw [h2, map_neg, hydef]; ring
    have h4 : (M:E) * e 1 * algebraMap F E p₀ * y
        = algebraMap F E (d p₀) * y - algebraMap F E p₀ * (D y + n * algebraMap F E b * y) := by
      apply mul_right_cancel₀ hSu
      linear_combination (y * aeval u S) * h1 - g * aeval u S * h3
        - ((M:E) * e 1 * y + (D y + n * algebraMap F E b * y)) * aeval u S * hgS
    simp only [map_inv₀, map_natCast, map_sub, map_div₀, map_mul]
    field_simp
    linear_combination -h4
  have key : ∀ k : ℕ, (2*k ≤ N+1 → ∃ q : ℚ, 0 < q ∧ Val v 0 (v^(2*k) * e (2*k)) (q:F)) ∧
      (2*k+1 ≤ N+1 → ∃ x y : ℚ, 0 < x ∧ 0 ≤ y ∧ (1 ≤ k → 0 < y) ∧
        Val v 0 (v^(2*k) * e (2*k+1)) ((x:F) * β - (y:F) * b)) := by
    intro k
    induction k with
    | zero =>
      exact ⟨fun _ => ⟨1, one_pos, (Val.const v 0 1).congr (by simp [h0]) (by simp)⟩,
        fun _ => ⟨1, 0, one_pos, le_rfl, by simp, he1.congr (by simp) (by simp)⟩⟩
    | succ k ih =>
      have hA : 2*(k+1) ≤ N+1 → ∃ q : ℚ, 0 < q ∧ Val v 0 (v^(2*(k+1)) * e (2*(k+1))) (q:F) := by
        intro hk
        obtain ⟨q, hq, h1⟩ := ih.1 (by omega)
        obtain ⟨x, y, -, -, -, h2⟩ := ih.2 (by omega)
        obtain ⟨i, hi⟩ : ∃ i, N = 2*k + 1 + i := ⟨N - (2*k+1), by omega⟩
        refine ⟨(((2*k+1:ℕ):ℚ)+1)⁻¹ * ((1+i) * q), by positivity, ?_⟩
        have V := ((((hVv.pow 2).mul (he1.mul h2)).sub ((hVv.pow 2).mul ((h2.D0 hv hd hT).add
          (h2.cmul ((2*k:ℕ) * b))))).add (h1.cmul (1 + (i:F)))).cmul (((2*k+1:ℕ):F)+1)⁻¹
        refine V.congr ?_ ?_
        · have hz := algebraMap_inv_mul_cancel_nat F (2*k+1) (v^(2*(k+1)) * e (2*(k+1)))
          rw [← hz]; congr 1
          have hr := hrec (2*k) (by omega)
          rw [D_vpow hDv]
          have huv2 : v^2 * u^2 = 1 := by rw [← mul_pow, huv, one_pow]
          rw [show 2*(k+1) = 2*k+2 by ring]
          simp only [map_natCast, map_mul, map_neg, map_add, map_one]
          have hNE : (N:E) = 2*k + 1 + i := by rw [hi]; push_cast; ring
          rw [hNE] at hr
          push_cast at hr ⊢
          linear_combination (-v^(2*k+2)) * hr - (1+(i:E)) * v^(2*k) * e (2*k) * huv2
        · push_cast; ring
      refine ⟨hA, ?_⟩
      intro hk
      obtain ⟨q, hq, h1⟩ := hA (by omega)
      obtain ⟨x, y, hx, hy1, -, h2⟩ := ih.2 (by omega)
      obtain ⟨i, hi⟩ : ∃ i, N = 2*k + 2 + i := ⟨N - (2*k+2), by omega⟩
      refine ⟨(((2*k+2:ℕ):ℚ)+1)⁻¹ * (q + (1+i) * x),
        (((2*k+2:ℕ):ℚ)+1)⁻¹ * ((2*k+2:ℕ) * q + (1+i) * y), by positivity, by positivity,
        fun _ => by positivity, ?_⟩
      have V := (((he1.mul h1).sub ((h1.D0 hv hd hT).add
          (h1.cmul ((2*k+2:ℕ) * b)))).add (h2.cmul (1 + (i:F)))).cmul (((2*k+2:ℕ):F)+1)⁻¹
      refine V.congr ?_ ?_
      · have hz := algebraMap_inv_mul_cancel_nat F (2*k+2) (v^(2*(k+1)) * e (2*(k+1)+1))
        rw [← hz]; congr 1
        have hr := hrec (2*k+1) (by omega)
        rw [D_vpow hDv]
        have huv2 : v^2 * u^2 = 1 := by rw [← mul_pow, huv, one_pow]
        rw [show 2*(k+1)+1 = 2*k+1+2 by ring, show 2*(k+1) = 2*k+1+1 by ring]
        simp only [map_natCast, map_mul, map_neg, map_add, map_one]
        have hNE : (N:E) = 2*k + 2 + i := by rw [hi]; push_cast; ring
        rw [hNE] at hr
        push_cast at hr ⊢
        linear_combination (-v^(2*k+2)) * hr - (1+(i:E)) * v^(2*k) * e (2*k+1) * huv2
      · rw [d_rat]; push_cast; ring
  rcases Nat.even_or_odd' N with ⟨k, hk | hk⟩
  · obtain ⟨x, y, hx, -, hy1, hV⟩ := (key k).2 (by omega)
    have hyp := hy1 (by omega)
    have hz : (x:F) * β - (y:F) * b = 0 := by
      refine hV.uniq hv ((Val.const v 0 0).congr ?_ rfl)
      rw [← hk, hend, mul_zero, map_zero]
    have hxF : (x:F) ≠ 0 := by exact_mod_cast hx.ne'
    refine no_exp_rat hconst hd hu hDu hp₀ (R := (M * y + n * x) / x) (by positivity) ?_
    have hβ' : (M:F) * β * p₀ = d p₀ - n * b * p₀ := by rw [hβ]; field_simp
    push_cast
    field_simp
    linear_combination (-(x:F)) * hβ' + (M:F) * p₀ * hz
  · obtain ⟨q, hq, hV⟩ := (key (k+1)).1 (by omega)
    refine hV.ne_zero hv (by exact_mod_cast hq.ne') ?_
    rw [show 2*(k+1) = N+1 by omega, hend, mul_zero]

/-- a rational function without zeros is the reciprocal of a polynomial -/
lemma reciprocal_of_no_zero [IsAlgClosed F] {u : E} (hu : Transcendental F u) {g : E}
    (hg0 : g ≠ 0)
    (hno : ∀ (a : F) (m : ℕ) (y : E) (c : F), 1 ≤ m → c ≠ 0 →
      g = (u - algebraMap F E a) ^ m * y → Val u a y c → False) :
    ∀ n : ℕ, ∀ P S : F[X], P.natDegree = n → S ≠ 0 → g * aeval u S = aeval u P →
      ∃ (S' : F[X]) (p₀ : F), S'.Monic ∧ p₀ ≠ 0 ∧ g * aeval u S' = algebraMap F E p₀ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P S hn hS h
    have hP : P ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact (mul_ne_zero hg0 (aeval_ne hu hS)) h
    by_cases hdeg : P.natDegree = 0
    · obtain ⟨p, rfl⟩ : ∃ p, P = C p := ⟨_, eq_C_of_natDegree_eq_zero hdeg⟩
      have hp : p ≠ 0 := by rintro rfl; simp at hP
      have hl : S.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hS
      refine ⟨S * C S.leadingCoeff⁻¹, p * S.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hS,
        mul_ne_zero hp (inv_ne_zero hl), ?_⟩
      rw [map_mul, ← mul_assoc, h, aeval_C, aeval_C, map_mul]
    · obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P (fun h0 => hdeg (natDegree_eq_of_degree_eq_some h0))
      have hqv : aeval u (X - C a) = u - algebraMap F E a := by simp
      have hq0 : u - algebraMap F E a ≠ 0 := by
        rw [← hqv]; exact aeval_ne hu (X_sub_C_ne_zero a)
      by_cases hSa : S.eval a = 0
      · obtain ⟨P1, rfl⟩ := dvd_iff_isRoot.2 ha
        obtain ⟨S1, rfl⟩ := dvd_iff_isRoot.2 (show IsRoot S a from hSa)
        have hP1 : P1 ≠ 0 := right_ne_zero_of_mul hP
        refine ih P1.natDegree ?_ P1 S1 rfl (right_ne_zero_of_mul hS) ?_
        · rw [natDegree_mul (X_sub_C_ne_zero a) hP1, natDegree_X_sub_C] at hn; omega
        · rw [map_mul, map_mul, hqv] at h
          apply mul_left_cancel₀ hq0
          linear_combination h
      · exfalso
        obtain ⟨P1, hP1, hP2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP a
        rw [dvd_iff_isRoot, IsRoot.def] at hP2
        have hSu := aeval_ne hu hS
        refine hno a (rootMultiplicity a P) (aeval u P1 / aeval u S) (P1.eval a / S.eval a)
          ((rootMultiplicity_pos hP).2 ha) (div_ne_zero hP2 hSa) ?_
          ⟨P1, S, hSa, div_mul_cancel₀ _ hSu, div_mul_cancel₀ _ hSa⟩
        rw [← mul_div_assoc, eq_div_iff hSu, h]
        conv_lhs => rw [hP1]
        rw [map_mul, map_pow, hqv]

/-- (A)+(B)+(C) -/
lemma no_log_derivative [IsAlgClosed F]
    (hconst : ∀ x : E, D x = 0 → ∃ c : F, algebraMap F E c = x)
    (hd : ∀ c, D (algebraMap F E c) = algebraMap F E (d c)) {u : E} {b : F}
    (hu : Transcendental F u) (hDu : D u = algebraMap F E b * u) {N : ℕ} (hN : 2 ≤ N)
    {e : ℕ → E} (h : Rec D (-u^2) N e) (hrat : Rat' F u (e 1)) {M : ℕ} (hM : 0 < M) {g : E}
    (hg0 : g ≠ 0) (hgrat : Rat' F u g) (hg : D g = M * e 1 * g) : False := by
  obtain ⟨P, S, hS, hPS⟩ := hgrat
  obtain ⟨S', p₀, hmon, hp₀, hgS⟩ := reciprocal_of_no_zero hu hg0 (by
    intro a m y c hm hc hgy hy
    by_cases ha : a = 0
    · subst ha
      exact no_zero_origin hconst hd hu hDu (by omega) h hrat hM hg hm
        (by simpa using hgy) hy hc
    · refine no_zero_away hd hu hDu (by omega) h hM hg ?_ hm hgy hy hc
      intro hκ
      refine no_exp hconst hd hu hDu ha (p := 1) (q := 1) one_pos ?_
      push_cast; linear_combination -hκ) _ P S rfl hS hPS
  exact no_reciprocal hconst hd hu hDu hN h hM hg hmon hp₀ hgS

/-- (D) no Riccati solution inside `F(u)` itself. -/
lemma no_rational_solution
    (hconst : ∀ x : E, D x = 0 → ∃ c : F, algebraMap F E c = x)
    (hd : ∀ c, D (algebraMap F E c) = algebraMap F E (d c)) {u : E} {b : F}
    (hu : Transcendental F u) (hDu : D u = algebraMap F E b * u) {w : E} (hw : Rat' F u w)
    (hR : D w + w ^ 2 = -u^2) : False := by
  classical
  have hT : D u = aeval u (C b * X) := by simp [hDu]
  set L : F[X] → F[X] := fun p => cD d p + derivative p * (C b * X) with hL
  have hLa : ∀ p, D (aeval u p) = aeval u (L p) := fun p => D_aeval hd hT p
  have hLc : ∀ p i, (L p).coeff i = d (p.coeff i) + i * b * p.coeff i := by
    intro p i
    simp only [hL, coeff_add, cD_coeff]
    rw [show derivative p * (C b * X) = derivative p * C b * X by ring]
    cases i with
    | zero => simp [mul_coeff_zero]
    | succ i => rw [coeff_mul_X, coeff_mul_C, coeff_derivative]; push_cast; ring
  have hinj : ∀ p q : F[X], aeval u p = aeval u q → p = q := by
    intro p q h
    by_contra hne
    exact aeval_ne hu (sub_ne_zero.2 hne) (by rw [map_sub, h, sub_self])
  have hLmul : ∀ p q, L (p * q) = L p * q + p * L q := by
    intro p q; apply hinj
    rw [← hLa, map_mul, Derivation.leibniz, hLa, hLa]; simp only [smul_eq_mul, map_add, map_mul]
    ring
  have hLadd : ∀ p q, L (p + q) = L p + L q := by
    intro p q; ext i; rw [hLc, coeff_add p q, map_add, coeff_add (L p) (L q), hLc, hLc]; ring
  obtain ⟨P, S, hcop, hS, hPS⟩ : ∃ P S : F[X], IsCoprime S P ∧ S ≠ 0 ∧
      w * aeval u S = aeval u P := by
    obtain ⟨P, S, hS, h⟩ := hw
    obtain ⟨G, A, B, S1, P1, hG, hS1, hP1, hbez⟩ : ∃ G A B S1 P1 : F[X], G ≠ 0 ∧ S = G * S1 ∧
        P = G * P1 ∧ G = S * A + P * B := by
      obtain ⟨S1, hS1⟩ := EuclideanDomain.gcd_dvd_left S P
      obtain ⟨P1, hP1⟩ := EuclideanDomain.gcd_dvd_right S P
      exact ⟨EuclideanDomain.gcd S P, _, _, S1, P1,
        fun h0 => hS (EuclideanDomain.gcd_eq_zero_iff.1 h0).1, hS1, hP1,
        EuclideanDomain.gcd_eq_gcd_ab S P⟩
    refine ⟨P1, S1, ⟨A, B, ?_⟩, ?_, ?_⟩
    · apply mul_left_cancel₀ hG
      rw [hS1, hP1] at hbez
      linear_combination -hbez
    · rintro rfl; rw [mul_zero] at hS1; exact hS hS1
    · apply mul_left_cancel₀ (aeval_ne hu hG)
      rw [hS1, hP1, map_mul, map_mul] at h
      linear_combination h
  -- write `w = S'/S + A` with `A` a polynomial
  have hD1 := congrArg D hPS
  rw [Derivation.leibniz, hLa, hLa] at hD1
  simp only [smul_eq_mul] at hD1
  have hmain : P * (P - L S) = S * (- (L P + X ^ 2 * S)) := by
    apply hinj
    simp only [map_mul, map_sub, map_neg, map_add, map_pow, aeval_X]
    rw [← hD1, ← hPS]
    linear_combination ((aeval u S)^2) * hR
  obtain ⟨A, hA⟩ := hcop.dvd_of_dvd_mul_left ⟨_, hmain⟩
  have hPA : P = L S + S * A := by linear_combination hA
  have star : L (L S) + 2 * A * L S + (L A + A * A + X ^ 2) * S = 0 := by
    apply mul_left_cancel₀ hS
    rw [hPA, hLadd, hLmul] at hmain
    rw [mul_zero]
    linear_combination hmain
  have hLdeg : ∀ p : F[X], (L p).natDegree ≤ p.natDegree := by
    intro p
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [hLc, coeff_eq_zero_of_natDegree_lt hi]; simp
  set n := S.natDegree with hn
  have hAdeg : A.natDegree ≤ 1 := by
    by_contra hcon
    have hA0 : A ≠ 0 := by rintro rfl; simp at hcon
    have h1 : (A * A * S).natDegree = A.natDegree + A.natDegree + n := by
      rw [natDegree_mul (mul_ne_zero hA0 hA0) hS, natDegree_mul hA0 hA0]
    have h2 : A * A * S = -(L (L S) + 2 * A * L S + L A * S + X ^ 2 * S) := by
      linear_combination star
    have b1 : (L (L S)).natDegree ≤ A.natDegree + n := by
      have := (hLdeg (L S)).trans (hLdeg S); omega
    have b2 : (2 * A * L S).natDegree ≤ A.natDegree + n := by
      have e : (2 * A * L S) = C 2 * (A * L S) := by rw [map_ofNat]; ring
      rw [e]
      exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le le_rfl (hLdeg S))
    have b3 : (L A * S).natDegree ≤ A.natDegree + n := natDegree_mul_le_of_le (hLdeg A) le_rfl
    have b4 : (X ^ 2 * S).natDegree ≤ A.natDegree + n :=
      (natDegree_mul_le_of_le (natDegree_X_pow_le 2) le_rfl).trans (by omega)
    have h3 : (A * A * S).natDegree ≤ A.natDegree + n := by
      rw [h2, natDegree_neg]
      exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le b1 b2) b3) b4
    omega
  obtain ⟨α, β, hαβ⟩ := exists_eq_X_add_C_of_natDegree_le_one hAdeg
  have hLA : L A = C (d α + b * α) * X + C (d β) := by
    ext i
    rw [hLc, hαβ]
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    rcases i with _ | _ | i
    · simp
    · simp
    · simp
  have star2 : L (L S) + C (2*α) * (X * L S) + C (2*β) * L S
      + C (d α + b * α + 2 * α * β) * (X * S) + C (d β + β ^ 2) * S
      + C (α ^ 2 + 1) * (X * (X * S)) = 0 := by
    rw [← star, hLA, hαβ]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_one]
    ring
  have hz : ∀ i, n < i → S.coeff i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt hi
  have hsn : S.coeff n ≠ 0 := by rw [hn]; exact leadingCoeff_ne_zero.2 hS
  have c2 := congrArg (fun q : F[X] => q.coeff (n+1+1)) star2
  simp only [coeff_add, coeff_C_mul, coeff_X_mul, hLc, coeff_zero] at c2
  rw [hz (n+1+1) (by omega), hz (n+1) (by omega)] at c2
  simp only [map_zero, mul_zero, add_zero, zero_add] at c2
  have hα2 : α ^ 2 + 1 = 0 := (mul_eq_zero.1 c2).resolve_right hsn
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα2
  have hdα : d α = 0 := by
    have h1 := congrArg d hα2
    rw [map_add, Derivation.leibniz_pow, Derivation.map_one_eq_zero, map_zero] at h1
    simpa [hα0] using h1
  rw [hα2] at star2
  have c1 := congrArg (fun q : F[X] => q.coeff (n+1)) star2
  simp only [coeff_add, coeff_C_mul, coeff_X_mul, hLc, coeff_zero] at c1
  rw [hz (n+1) (by omega), hdα] at c1
  simp only [map_zero, mul_zero, zero_mul, add_zero, zero_add] at c1
  set sn := S.coeff n with hsndef
  have c1' : 2 * d sn = -((2 * n + 1) * b + 2 * β) * sn := by
    apply mul_left_cancel₀ hα0; linear_combination c1
  -- lowest coefficient
  set m := S.natTrailingDegree with hm
  have hlow : ∀ i, i < m → S.coeff i = 0 := fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi
  have hsm : S.coeff m ≠ 0 := by
    exact trailingCoeff_nonzero_iff_nonzero.2 hS
  have hmn : m ≤ n := natTrailingDegree_le_natDegree S
  have hXlow : ∀ p : F[X], (∀ i, i < m → p.coeff i = 0) → (X * p).coeff m = 0 := by
    intro p hp
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h]; simp [mul_coeff_zero]
    · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [hk, coeff_X_mul]; exact hp k (by omega)
  have c0 := congrArg (fun q : F[X] => q.coeff m) star2
  simp only [coeff_add, coeff_C_mul, coeff_zero] at c0
  rw [hXlow S hlow, hXlow (L S) (fun i hi => by rw [hLc, hlow i hi]; simp)] at c0
  simp only [hLc, map_zero, zero_mul, mul_zero, add_zero] at c0
  set sm := S.coeff m with hsmdef
  obtain ⟨z, hz0, hdz⟩ : ∃ z : F, z ≠ 0 ∧ d z = -(m * b + β) * z := by
    by_cases hy : d sm + m * b * sm + β * sm = 0
    · exact ⟨sm, hsm, by linear_combination hy⟩
    · refine ⟨_, hy, ?_⟩
      have e1 : d (β * sm) = β * d sm + sm * d β := by simp [Derivation.leibniz]
      rw [map_add, e1]
      linear_combination c0
  have hx0 : z ^ 2 / sn ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ hsn)
  obtain ⟨k, hk⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  refine no_exp hconst hd hu hDu hx0 (p := 2 * k + 1) (q := 1) (by omega) ?_
  have e1 : z ^ 2 / sn ^ 2 * sn ^ 2 = z ^ 2 := div_mul_cancel₀ _ (pow_ne_zero _ hsn)
  have e2 := congrArg d e1
  rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow] at e2
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at e2
  norm_num at e2
  rw [hdz] at e2
  have hnF : (n:F) = m + k := by rw [hk]; push_cast; ring
  rw [hnF] at c1'
  set x := z ^ 2 / sn ^ 2
  apply mul_right_cancel₀ (pow_ne_zero 2 hsn)
  push_cast
  linear_combination e2 - x * sn * c1' + 2 * (m * b + β) * e1

section norm
variable {K : Type*} [Field K] [CharZero K] [Algebra K E] {dK : Derivation ℤ K K}

lemma D_prod (D : Derivation ℤ E E) {ι : Type*} (s : Finset ι) (f G : ι → E)
    (h : ∀ i ∈ s, D (f i) = G i * f i) : D (∏ i ∈ s, f i) = (∑ i ∈ s, G i) * ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz,
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi)), h a (Finset.mem_insert_self a s)]
    simp only [smul_eq_mul]; ring

open IntermediateField in
/-- the norm of `P'(w)` (the discriminant) turns the trace into a logarithmic derivative -/
lemma exists_g [IsAlgClosed E]
    (hd : ∀ c, D (algebraMap K E c) = algebraMap K E (dK c)) {w : E} {r : K}
    (hint : IsIntegral K w) (hw : D w + w ^ 2 = algebraMap K E r) :
    ∃ g : K, g ≠ 0 ∧ D (algebraMap K E g) = (2 * (((minpoly K w).natDegree : E) - 1)) *
      algebraMap K E ((minpoly K w).coeff ((minpoly K w).natDegree - 1)) * algebraMap K E g := by
  classical
  have hI := minpoly_identity hd hint hw
  have hNpos : 0 < (minpoly K w).natDegree := minpoly.natDegree_pos hint
  have hsep : (minpoly K w).Separable := (minpoly.irreducible hint).separable
  haveI : FiniteDimensional K K⟮w⟯ := adjoin.finiteDimensional hint
  have hfr : Module.finrank K K⟮w⟯ = (minpoly K w).natDegree := adjoin.finrank hint
  have hmg : minpoly K (AdjoinSimple.gen K w) = minpoly K w := minpoly_gen K w
  have htr : Algebra.trace K K⟮w⟯ (AdjoinSimple.gen K w)
      = - (minpoly K w).coeff ((minpoly K w).natDegree - 1) := by
    have h1 := PowerBasis.trace_gen_eq_nextCoeff_minpoly (adjoin.powerBasis hint)
    rw [adjoin.powerBasis_gen, hmg] at h1
    rw [h1, nextCoeff_of_natDegree_pos hNpos]
  set P := minpoly K w with hP
  set N := P.natDegree with hN
  set e₁ := P.coeff (N - 1) with he₁
  have hcomm : derivative (cD dK P) = cD dK (derivative P) := by
    ext i
    rw [coeff_derivative, cD_coeff, cD_coeff, coeff_derivative, Derivation.leibniz]
    have : dK ((i:K) + 1) = 0 := by
      rw [map_add, Derivation.map_natCast, Derivation.map_one_eq_zero, add_zero]
    rw [this]; simp [mul_comm]
  have hroot : ∀ x : E, aeval x P = 0 → aeval x (derivative P) ≠ 0 ∧
      D (aeval x (derivative P)) =
        (2 * x + algebraMap K E e₁ - N * x) * aeval x (derivative P) := by
    intro x hx
    have hne := hsep.aeval_derivative_ne_zero hx
    refine ⟨hne, ?_⟩
    have h1 := congrArg (aeval x) hI
    simp only [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, map_zero, hx,
      map_natCast, zero_mul, sub_zero] at h1
    have h2 := D_aeval' hd x P
    rw [hx, map_zero] at h2
    have h3 : D x = algebraMap K E r - x ^ 2 := by
      apply mul_left_cancel₀ hne; linear_combination -h1 - h2
    have h4 := congrArg (fun q => aeval x (derivative q)) hI
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_C, derivative_X_pow,
      derivative_X, hcomm, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, map_zero, hx,
      map_natCast, zero_mul, sub_zero, zero_add, mul_one, zero_sub, map_one,
      derivative_natCast] at h4
    have h5 : aeval x (2 : K[X]) = (2 : E) := map_ofNat _ 2
    rw [D_aeval' hd, h3]
    norm_num at h4
    rw [h5] at h4
    linear_combination h4
  have hσ : ∀ σ : K⟮w⟯ →ₐ[K] E, aeval (σ (AdjoinSimple.gen K w)) P = 0 := by
    intro σ
    rw [aeval_algHom_apply, ← hmg, minpoly.aeval, map_zero]
  set f : K⟮w⟯ := aeval (AdjoinSimple.gen K w) (derivative P) with hf
  have hnorm := Algebra.norm_eq_prod_embeddings K E f
  have hσf : ∀ σ : K⟮w⟯ →ₐ[K] E, σ f = aeval (σ (AdjoinSimple.gen K w)) (derivative P) := by
    intro σ; rw [hf, aeval_algHom_apply]
  refine ⟨Algebra.norm K f, ?_, ?_⟩
  · intro h0
    rw [h0, map_zero] at hnorm
    obtain ⟨σ, -, h1⟩ := Finset.prod_eq_zero_iff.1 hnorm.symm
    rw [hσf] at h1
    exact (hroot _ (hσ σ)).1 h1
  · rw [hnorm, D_prod D Finset.univ (fun σ : K⟮w⟯ →ₐ[K] E => σ f)
      (fun σ => 2 * σ (AdjoinSimple.gen K w) + algebraMap K E e₁ - N * σ (AdjoinSimple.gen K w))
      (fun σ _ => by simp only [hσf]; exact (hroot _ (hσ σ)).2)]
    congr 1
    have hs : ∑ σ : K⟮w⟯ →ₐ[K] E, σ (AdjoinSimple.gen K w) = - algebraMap K E e₁ := by
      rw [← trace_eq_sum_embeddings E, htr, map_neg]
    have hcard : (Finset.univ : Finset (K⟮w⟯ →ₐ[K] E)).card = N := by
      rw [Finset.card_univ, AlgHom.card, hfr]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs,
      Finset.sum_const, hcard, nsmul_eq_mul]
    ring
end norm

open IntermediateField in
/-- **Base case.** No algebraic function over `F(u)` solves `w' + w² = -u²`. -/
theorem no_algebraic_solution [IsAlgClosed F] [IsAlgClosed E]
    (hconst : ∀ x : E, D x = 0 → ∃ c : F, algebraMap F E c = x)
    (hd : ∀ c, D (algebraMap F E c) = algebraMap F E (d c)) {u : E} {b : F}
    (hu : Transcendental F u) (hDu : D u = algebraMap F E b * u) {w : E}
    (hw : IsAlgebraic F⟮u⟯ w) (hR : D w + w ^ 2 = -u^2) : False := by
  have hst := adjoin_stable (D := D) hd (v := u) (T := C b * X) (by simp [hDu])
  haveI : CharZero F⟮u⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮u⟯).injective
  have hint := hw.isIntegral
  have hNpos : 0 < (minpoly F⟮u⟯ w).natDegree := minpoly.natDegree_pos hint
  have hu2 : -u^2 ∈ F⟮u⟯ := neg_mem (pow_mem (mem_adjoin_simple_self F u) 2)
  have hR' : D w + w ^ 2 = algebraMap F⟮u⟯ E ⟨-u^2, hu2⟩ := hR
  rcases Nat.lt_or_ge (minpoly F⟮u⟯ w).natDegree 2 with h1 | h2
  · have h1' : (minpoly F⟮u⟯ w).natDegree = 1 := by omega
    obtain ⟨w', hw'⟩ := minpoly.natDegree_eq_one_iff.1 h1'
    exact no_rational_solution hconst hd hu hDu (rat_of_mem (hw' ▸ w'.2)) hR
  · obtain ⟨e, he, he1⟩ := rec_of_minpoly (d := resD D F⟮u⟯ hst) (resD_coe _ hst) hint hR'
    obtain ⟨g, hg0, hg⟩ := exists_g (dK := resD D F⟮u⟯ hst) (resD_coe _ hst) hint hR'
    rw [← he1] at hg
    refine no_log_derivative hconst hd hu hDu h2 (he.map (D := D) (resD_coe _ hst))
      (rat_of_mem (e 1).2) (M := 2 * ((minpoly F⟮u⟯ w).natDegree - 1)) (by omega)
      (g := algebraMap F⟮u⟯ E g) (by simpa using hg0) (rat_of_mem g.2) ?_
    rw [hg]
    push_cast [Nat.cast_sub (show 1 ≤ (minpoly F⟮u⟯ w).natDegree by omega)]
    ring

end base


section tower
variable {E : Type*} [Field E] [CharZero E]

lemma alg_of_le {A B E : Type*} [Field A] [Field B] [Field E] [Algebra A E] [Algebra B E]
    (h : ∀ a : A, ∃ b : B, algebraMap B E b = algebraMap A E a) {x : E}
    (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  have hl : p.map (algebraMap A E) ∈ lifts (algebraMap B E) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact h _
  obtain ⟨q, hq⟩ := (mem_lifts _).1 hl
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    exact hp ((Polynomial.map_eq_zero _).1 hq.symm)
  · rw [aeval_def, eval₂_eq_eval_map, hq, ← eval₂_eq_eval_map, ← aeval_def, hpx]

lemma mem_of_alg {A E : Type*} [Field A] [Field E] [Algebra A E] [IsAlgClosed A] {x : E}
    (hx : IsAlgebraic A x) : ∃ a : A, algebraMap A E a = x := by
  have := minpoly.mem_range_of_degree_eq_one A x
    (IsAlgClosed.degree_eq_one_of_irreducible A (minpoly.irreducible hx.isIntegral))
  exact this

/-- Differential subfields reached from `K₀` by algebraic extensions, adjoining integrals
and adjoining exponentials of integrals: Liouville's "closed form" towers. -/
inductive Liouvillian (D : Derivation ℤ E E) (K₀ : Subfield E) : Subfield E → Prop
  | base : Liouvillian D K₀ K₀
  | algebraic {K L : Subfield E} : Liouvillian D K₀ K → K ≤ L → (∀ x ∈ L, D x ∈ L) →
      (∀ x ∈ L, IsAlgebraic K x) → Liouvillian D K₀ L
  | integral {K : Subfield E} {t : E} : Liouvillian D K₀ K → D t ∈ K →
      Liouvillian D K₀ (Subfield.closure (K ∪ {t}))
  | exponential {K : Subfield E} {t c : E} : Liouvillian D K₀ K → c ∈ K → D t = c * t →
      Liouvillian D K₀ (Subfield.closure (K ∪ {t}))

def Good (D : Derivation ℤ E E) (u : E) (K : Subfield E) : Prop :=
  (∀ x ∈ K, D x ∈ K) ∧ u ∈ K ∧ ∀ w, IsAlgebraic K w → D w + w ^ 2 ≠ -u^2

lemma algClosure_stable (D : Derivation ℤ E E) (K : Subfield E) (hK : ∀ x ∈ K, D x ∈ K) :
    ∀ x ∈ algebraicClosure K E, D x ∈ algebraicClosure K E := by
  intro x hx
  have hint : IsIntegral K x := (mem_algebraicClosure_iff.1 hx).isIntegral
  haveI : CharZero K := (algebraMap K E).charZero
  let d : Derivation ℤ K K := Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun x => (⟨D x, hK x x.2⟩ : K)
      map_zero' := by apply Subtype.ext; simp
      map_add' := by intro x y; apply Subtype.ext; simp })
    (by intro a b; apply Subtype.ext; simp [Derivation.leibniz])
  have hd : ∀ c : K, D (algebraMap K E c) = algebraMap K E (d c) := fun _ => rfl
  have h1 := D_aeval' hd x (minpoly K x)
  rw [minpoly.aeval, map_zero] at h1
  have hne := (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval K x)
  have hmem : ∀ p : K[X], aeval x p ∈ algebraicClosure K E := by
    intro p
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => IntermediateField.smul_mem _ (pow_mem hx i)
  have h2 : D x = - aeval x (cD d (minpoly K x)) / aeval x (derivative (minpoly K x)) := by
    rw [eq_div_iff hne]; linear_combination -h1
  rw [h2]
  exact div_mem (neg_mem (hmem _)) (hmem _)

lemma closure_stable (D : Derivation ℤ E E) {s : Set E}
    (h : ∀ x ∈ s, D x ∈ Subfield.closure s) :
    ∀ x ∈ Subfield.closure s, D x ∈ Subfield.closure s := by
  intro x hx
  induction hx using Subfield.closure_induction with
  | mem x hx => exact h x hx
  | one => rw [Derivation.map_one_eq_zero]; exact zero_mem _
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | neg x _ h1 => rw [map_neg]; exact neg_mem h1
  | inv x hx h1 =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) h1
  | mul x y hx hy h1 h2 =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx h2) (mul_mem hy h1)

open IntermediateField in
lemma good_adjoin [IsAlgClosed E] {D : Derivation ℤ E E} {u : E} {K : Subfield E}
    (hG : Good D u K) {t : E} (ht : D t ∈ K ∨ ∃ c ∈ K, D t = c * t) :
    Good D u (Subfield.closure (K ∪ {t})) := by
  obtain ⟨hst, huK, hno⟩ := hG
  have hsub : (K : Set E) ⊆ Subfield.closure ((K : Set E) ∪ {t}) :=
    fun x hx => Subfield.subset_closure (Or.inl hx)
  have htc : t ∈ Subfield.closure ((K : Set E) ∪ {t}) := Subfield.subset_closure (Or.inr rfl)
  refine ⟨closure_stable D ?_, hsub huK, ?_⟩
  · rintro x (hx | rfl)
    · exact hsub (hst x hx)
    · rcases ht with h | ⟨c, hc, h⟩
      · exact hsub h
      · rw [h]; exact mul_mem (hsub hc) htc
  intro w hw hR
  let A := algebraicClosure K E
  haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  haveI : CharZero A := (algebraMap A E).charZero
  have hKA : ∀ x ∈ K, x ∈ A := fun x hx => A.algebraMap_mem (⟨x, hx⟩ : K)
  have hAst := algClosure_stable D K hst
  have hbad : ∀ x ∈ A, D x + x ^ 2 ≠ -u^2 := fun x hx => hno x (mem_algebraicClosure_iff.1 hx)
  by_cases htA : IsAlgebraic A t
  · obtain ⟨t', ht'⟩ := mem_of_alg htA
    have hle : Subfield.closure ((K : Set E) ∪ {t}) ≤ A.toSubfield := by
      rw [Subfield.closure_le]
      rintro x (hx | rfl)
      · exact hKA x hx
      · rw [← ht']; exact t'.2
    have hwA : IsAlgebraic A w := alg_of_le (fun a => ⟨⟨a.1, hle a.2⟩, rfl⟩) hw
    obtain ⟨w', hw'⟩ := mem_of_alg hwA
    exact hbad w (hw' ▸ w'.2) hR
  · have hle : Subfield.closure ((K : Set E) ∪ {t}) ≤ (A⟮t⟯).toSubfield := by
      rw [Subfield.closure_le]
      rintro x (hx | rfl)
      · exact (A⟮t⟯).algebraMap_mem (⟨x, hKA x hx⟩ : A)
      · exact mem_adjoin_simple_self A x
    have hwt : IsAlgebraic A⟮t⟯ w := alg_of_le (fun a => ⟨⟨a.1, hle a.2⟩, rfl⟩) hw
    have hu2 : -u^2 ∈ A := neg_mem (pow_mem (hKA u huK) 2)
    have hR' : D w + w ^ 2 = algebraMap A E ⟨-u^2, hu2⟩ := hR
    have hd := resD_coe (D := D) A hAst
    have fin : (∃ a : A, resD D A hAst a + a ^ 2 = ⟨-u^2, hu2⟩) → False := by
      rintro ⟨a, ha⟩
      refine hbad a a.2 ?_
      have := congrArg (algebraMap A E) ha
      rw [map_add, map_pow, ← hd] at this
      exact this
    rcases ht with h | ⟨c, hc, h⟩
    · have ht0 : t ≠ 0 := by rintro rfl; exact htA isAlgebraic_zero
      have htinv : Transcendental A t⁻¹ := fun h1 => htA (by simpa using h1.inv)
      have hmem : t ∈ A⟮t⁻¹⟯ := by simpa using inv_mem (mem_adjoin_simple_self A t⁻¹)
      have hle2 : A⟮t⟯ ≤ A⟮t⁻¹⟯ := adjoin_simple_le_iff.2 hmem
      have hwt' : IsAlgebraic A⟮t⁻¹⟯ w := alg_of_le (fun a => ⟨⟨a.1, hle2 a.2⟩, rfl⟩) hwt
      refine fin (descent htinv hd (H := - C (⟨D t, hKA _ h⟩ : A) * X) ?_ hwt' hR')
      rw [Derivation.leibniz_inv]
      simp only [smul_eq_mul, map_mul, map_neg, aeval_C, aeval_X]
      change -t⁻¹ ^ 2 * D t = t⁻¹ * (-(D t) * t⁻¹)
      ring
    · refine fin (descent htA hd (H := C (⟨c, hKA _ hc⟩ : A)) ?_ hwt hR')
      rw [h, aeval_C]
      change c * t = t * c
      ring

variable {F : Type*} [Field F] [CharZero F] [Algebra F E]

open IntermediateField in
lemma good_of_liouvillian [IsAlgClosed F] [IsAlgClosed E] {d : Derivation ℤ F F}
    {D : Derivation ℤ E E} (hd : ∀ c, D (algebraMap F E c) = algebraMap F E (d c))
    (hconst : ∀ x : E, D x = 0 → ∃ c : F, algebraMap F E c = x) {u : E} {b : F}
    (hu : Transcendental F u) (hDu : D u = algebraMap F E b * u)
    {L : Subfield E} (hL : Liouvillian D (F⟮u⟯).toSubfield L) : Good D u L := by
  induction hL with
  | base =>
    refine ⟨adjoin_stable hd (T := C b * X) (by simp [hDu]), mem_adjoin_simple_self F u, ?_⟩
    intro w hw hR
    exact no_algebraic_solution hconst hd hu hDu
      (alg_of_le (fun a => ⟨⟨a.1, a.2⟩, rfl⟩) hw) hR
  | algebraic _ hKL hst halg ih =>
    rename_i K L' _
    refine ⟨hst, hKL ih.2.1, ?_⟩
    intro w hw
    let A := algebraicClosure K E
    haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    have hwA : IsAlgebraic A w :=
      alg_of_le (fun a => ⟨⟨a.1, mem_algebraicClosure_iff.2 (halg a.1 a.2)⟩, rfl⟩) hw
    obtain ⟨w', hw'⟩ := mem_of_alg hwA
    exact ih.2.2 w (mem_algebraicClosure_iff.1 (hw' ▸ w'.2))
  | integral _ ht ih => exact good_adjoin ih (Or.inl ht)
  | exponential _ hc ht ih => exact good_adjoin ih (Or.inr ⟨_, hc, ht⟩)

open IntermediateField in
/-- **Main theorem.** Let `F` be an algebraically closed differential field containing all
constants, and `u` an exponential of an integral over `F`, transcendental over `F`.
Then `x'' + u² x = 0` has no nonzero solution in any Liouvillian tower over `F(u)`. -/
theorem no_closed_form [IsAlgClosed F] [IsAlgClosed E] {d : Derivation ℤ F F}
    {D : Derivation ℤ E E} (hd : ∀ c, D (algebraMap F E c) = algebraMap F E (d c))
    (hconst : ∀ x : E, D x = 0 → ∃ c : F, algebraMap F E c = x) {u : E} {b : F}
    (hu : Transcendental F u) (hDu : D u = algebraMap F E b * u)
    {L : Subfield E} (hL : Liouvillian D (F⟮u⟯).toSubfield L) {x : E} (hx : x ∈ L)
    (hode : D (D x) + u^2 * x = 0) : x = 0 := by
  have hgood := good_of_liouvillian hd hconst hu hDu hL
  by_contra hx0
  have hw : D x / x ∈ L := div_mem (hgood.1 x hx) hx
  refine hgood.2.2 (D x / x) (isAlgebraic_algebraMap (⟨_, hw⟩ : L)) ?_
  have e1 : D x / x * x = D x := div_mul_cancel₀ _ hx0
  have e2 := congrArg D e1
  rw [Derivation.leibniz] at e2
  simp only [smul_eq_mul] at e2
  apply mul_right_cancel₀ hx0
  linear_combination e2 + D x / x * e1 + hode

end tower

section physics
variable {E : Type*} [Field E]

/-- **Exact renormalised equation, for any force law.** With `θ = -(z/ω) d/dt` (that is
`d/d ln z`, where `z` is the phase still to come), `x'' + ω² f = 0` becomes
`θθx + 2ν θx + z² f = 0`, where `2ν = θ(ω/z)/(ω/z)`. Here `f` is any function: `f = x` is the
spring and `f = sin x` the pendulum. -/
theorem renormalised_force (D : Derivation ℤ E E) {z ω x f : E} (hz : z ≠ 0) (hω : ω ≠ 0)
    (θ : E → E) (hθ : ∀ g, θ g = -(z / ω) * D g) :
    D (D x) + ω ^ 2 * f
      = (ω / z) ^ 2 * (θ (θ x) + θ (ω / z) / (ω / z) * θ x + z ^ 2 * f) := by
  obtain ⟨q, hq⟩ : ∃ q, q = z / ω := ⟨_, rfl⟩
  have hq0 : q ≠ 0 := by rw [hq]; exact div_ne_zero hz hω
  have hinv : ω / z = q⁻¹ := by rw [hq, inv_div]
  have hzq : z = q * ω := by rw [hq, div_mul_cancel₀ _ hω]
  have h1 : D (q⁻¹) = -(q⁻¹) ^ 2 * D q := by rw [Derivation.leibniz_inv, smul_eq_mul]
  have h2 : θ (θ x) = q ^ 2 * D (D x) + q * D q * D x := by
    rw [hθ (θ x), hθ x, ← hq, Derivation.leibniz, map_neg]
    simp only [smul_eq_mul]; ring
  rw [h2, hinv, hθ q⁻¹, hθ x, ← hq, h1, hzq]
  field_simp
  ring

/-- **Exact renormalised spring equation.** -/
theorem renormalised (D : Derivation ℤ E E) {z ω x : E} (hz : z ≠ 0) (hω : ω ≠ 0)
    (θ : E → E) (hθ : ∀ g, θ g = -(z / ω) * D g) :
    D (D x) + ω ^ 2 * x
      = (ω / z) ^ 2 * (θ (θ x) + θ (ω / z) / (ω / z) * θ x + z ^ 2 * x) :=
  renormalised_force D hz hω θ hθ

/-- **The running index measures the Painlevé obstruction.** If `2ν = (z/ω)'` and `z' = -ω`,
then `(z/ω)² (ln k)'' = 4 (θν + ν(1 + 2ν))` for `k = ω²`. -/
theorem painleve_obstruction (D : Derivation ℤ E E) {z ω ν : E} (hω : ω ≠ 0)
    (hD : D z = -ω) (hν : 2 * ν = D (z / ω)) :
    (z / ω) ^ 2 * (2 * D (D ω / ω)) = 4 * (-(z / ω) * D ν + ν * (1 + 2 * ν)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = z / ω := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = D ω / ω := ⟨_, rfl⟩
  have hzq : q * ω = z := by rw [hq, div_mul_cancel₀ _ hω]
  have hrω : r * ω = D ω := by rw [hr, div_mul_cancel₀ _ hω]
  rw [← hq] at hν ⊢
  rw [← hr]
  have h1 : D q = -1 - q * r := by
    have h := congrArg D hzq
    rw [Derivation.leibniz, hD, ← hrω] at h
    simp only [smul_eq_mul] at h
    apply mul_right_cancel₀ hω
    linear_combination h
  have h2 : 2 * D ν = -(q * D r + r * D q) := by
    have h := congrArg D hν
    rw [h1, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz,
      Derivation.leibniz] at h
    have h3 : D (2 : E) = 0 := by exact_mod_cast Derivation.map_natCast D 2
    rw [h3] at h
    simp only [smul_eq_mul] at h
    linear_combination h
  linear_combination (2 * q) * h2 - (2 + 4 * ν + 2 * D q) * hν - (2 * D q) * h1

/-- **Only an ageless spring avoids generating everything.** A space of `2×2` matrices closed
under commutators that contains the generators `[[0,1],[-k,0]]` for two different stiffnesses
contains every trace-free matrix. -/
theorem aging_generates {a b : ℝ} (hab : a ≠ b) (𝔥 : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ))
    (hbr : ∀ X ∈ 𝔥, ∀ Y ∈ 𝔥, X * Y - Y * X ∈ 𝔥)
    (ha : !![0, 1; -a, 0] ∈ 𝔥) (hb : !![0, 1; -b, 0] ∈ 𝔥)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M 0 0 + M 1 1 = 0) : M ∈ 𝔥 := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hF : !![0, 0; 1, 0] ∈ 𝔥 := by
    have h := 𝔥.smul_mem (b - a)⁻¹ (𝔥.sub_mem ha hb)
    convert h using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    field_simp
    ring
  have hE : !![0, 1; 0, 0] ∈ 𝔥 := by
    have h := 𝔥.add_mem ha (𝔥.smul_mem a hF)
    convert h using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hH : !![1, 0; 0, -1] ∈ 𝔥 := by
    have h := hbr _ hE _ hF
    convert h using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h := 𝔥.add_mem (𝔥.add_mem (𝔥.smul_mem (M 0 0) hH) (𝔥.smul_mem (M 0 1) hE))
    (𝔥.smul_mem (M 1 0) hF)
  convert h using 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  linear_combination hM

/-- **Terminal velocity.** If `B` is the solution with `B → 1`, `x B' → 0`, every solution
satisfies `x' → x'(0)B(0) - x(0)B'(0)`. -/
theorem terminal_velocity {k x x' B B' : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (x' t) t) (hx' : ∀ t, HasDerivAt x' (-(k t) * x t) t)
    (hB : ∀ t, HasDerivAt B (B' t) t) (hB' : ∀ t, HasDerivAt B' (-(k t) * B t) t)
    (h1 : Filter.Tendsto B Filter.atTop (nhds 1))
    (h2 : Filter.Tendsto (fun t => x t * B' t) Filter.atTop (nhds 0)) :
    Filter.Tendsto x' Filter.atTop (nhds (x' 0 * B 0 - x 0 * B' 0)) := by
  have hW : ∀ t, x' t * B t - x t * B' t = x' 0 * B 0 - x 0 * B' 0 := by
    have hder : ∀ t, HasDerivAt (fun t => x' t * B t - x t * B' t) 0 t := by
      intro t
      have := ((hx' t).mul (hB t)).sub ((hx t).mul (hB' t))
      convert this using 1
      ring
    intro t
    exact is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
      (fun s => (hder s).deriv) t 0
  have h3 : Filter.Tendsto (fun t => ((x' 0 * B 0 - x 0 * B' 0) + x t * B' t) / B t)
      Filter.atTop (nhds (((x' 0 * B 0 - x 0 * B' 0) + 0) / 1)) :=
    (tendsto_const_nhds.add h2).div h1 one_ne_zero
  rw [add_zero, div_one] at h3
  refine h3.congr' ?_
  filter_upwards [h1.eventually_ne one_ne_zero] with t ht
  rw [div_eq_iff ht, ← hW t]; ring

/-- **Exactly solvable partner.** Damping `ε/2` makes the leading WKB phase exact:
`x = cos((2/ε)e^{-εt/2})` solves `x'' + (ε/2)x' + e^{-εt}x = 0`. -/
theorem solvable_partner {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    let x := fun t : ℝ => Real.cos (2 / ε * Real.exp (-(ε * t / 2)))
    let x' := fun t : ℝ => Real.exp (-(ε * t / 2)) * Real.sin (2 / ε * Real.exp (-(ε * t / 2)))
    HasDerivAt x (x' t) t ∧
    HasDerivAt x' (-(ε / 2) * x' t - Real.exp (-(ε * t)) * x t) t := by
  intro x x'
  have hE : HasDerivAt (fun t : ℝ => Real.exp (-(ε * t / 2)))
      (Real.exp (-(ε * t / 2)) * (-(ε / 2))) t := by
    have : HasDerivAt (fun t : ℝ => -(ε * t / 2)) (-(ε / 2)) t := by
      have h := (hasDerivAt_id t).const_mul (-(ε / 2))
      have hf : (fun t : ℝ => -(ε * t / 2)) = fun y => -(ε / 2) * id y := by
        funext y; simp only [id]; ring
      rw [hf]
      convert h using 1
      ring
    exact this.exp
  have hP := hE.const_mul (2 / ε)
  refine ⟨?_, ?_⟩
  · convert hP.cos using 1
    simp only [x']; field_simp
  · convert hE.mul hP.sin using 1
    have : Real.exp (-(ε * t)) = Real.exp (-(ε * t / 2)) * Real.exp (-(ε * t / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [x, x', this]; field_simp; ring

end physics

#print axioms no_closed_form
#print axioms renormalised_force
#print axioms renormalised
#print axioms painleve_obstruction
#print axioms aging_generates
#print axioms terminal_velocity
#print axioms solvable_partner
end AgingSpring

