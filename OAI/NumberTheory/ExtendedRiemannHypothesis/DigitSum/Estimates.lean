module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitIndex
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Scalar estimates for accumulating digits

We use the manuscript's precision level at *each* index independently.
We don't need the additional reduction to just three circuits.
The tail is controlled directly: any polynomial in `log(k+log m)`
at depth `k = N - j ≥ 1` from the end
is absorbed by `c k + (log m)^(1/4)`, even leaving room for inexpensive
summation. We allow a bounded cumulative expenditure, charging both price
errors and log-width errors against the same `1/k^2` schedule.

`D` denotes the uniform digit size/error constant in `HasDigitCircuits`
(not a site). `Fits` says the width bounds can cover both initialization
and each step.

Asymptotic estimates here are proved directly via elementary Mathlib real bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Primes Real Filter

/-- Extra digits, as in the paper. -/
def extra (m : ℕ) : ℕ := ⌊√(log m)⌋₊

/-- A smaller log-width overhead. -/
def slack (m : ℕ) : ℝ := √(√(log m))

lemma slack_nonneg (m : ℕ) : 0 ≤ slack m :=
  sqrt_nonneg _

/-- Credit at the start of step `j`: charge errors from that
step to the increment `credit (j + 1) - credit j`. -/
def credit (N j : ℕ) : ℝ := 2 / ((N : ℝ) - j + 1)

lemma credit_nonneg {N j : ℕ} (h : j ≤ N) : 0 ≤ credit N j :=
  div_nonneg (by norm_num) (add_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (by norm_num))

lemma credit_end (N : ℕ) : credit N N = 2 := by simp [credit]

private lemma credit_step {N j : ℕ} (h : j < N) :
    credit N j + 1 / ((N : ℝ) - j) ^ 2 ≤ credit N (j + 1) := by
  have h' : (j : ℝ) + 1 ≤ N := by exact_mod_cast h
  unfold credit
  push_cast
  rw [← sub_sub, sub_add_cancel]
  have hpos : 0 < (N : ℝ) - j := by linarith
  field_simp
  linarith

/-- Adding a vector/signal of log width `z` costs at most the credit increment. -/
private lemma add_exp_le {N j : ℕ} (h : j < N) {w z : ℝ}
    (hz : z + log (((N : ℝ) - j) ^ 2) ≤ w) :
    exp (w + credit N j) + exp z ≤ exp (w + credit N (j + 1)) := by
  have ht : 0 < ((N : ℝ) - j) ^ 2 :=
    pow_pos (sub_pos.mpr (by exact_mod_cast h)) _
  let t := 1 / ((N : ℝ) - j) ^ 2
  have hz' : exp z ≤ exp (w + credit N j) * t := by
    dsimp [t]
    rw [← mul_div_assoc, mul_one, le_div_iff₀ ht]
    nth_rw 1 [← exp_log ht]
    rw [← Real.exp_add, exp_le_exp]
    exact hz.trans (le_add_of_nonneg_right (credit_nonneg h.le))
  calc
    _ ≤ exp (w + credit N j) + exp (w + credit N j) * t := by gcongr
    _ ≤ exp (w + credit N j) * exp t := by
      rw [← mul_one_add]
      gcongr
      linarith [Real.add_one_le_exp t]
    _ ≤ _ := by
      rw [← Real.exp_add, exp_le_exp, add_assoc]
      exact add_le_add le_rfl (credit_step h)

variable {sa : ScaleParams}

/-- Pay one unit of normalized digit losses with a credit increment. -/
lemma credit_step_τ {q : ℕ} {s : Scale q sa} (d : Digit s) :
    credit s.N d.j + d.τ ≤ credit s.N (d.j + 1) := by
  apply le_trans _ (credit_step d.lt)
  rw [Digit.τ, ← one_div]
  have hk : 0 < (s.N : ℝ) - d.j := sub_pos.mpr (by exact_mod_cast d.lt)
  have hm : 1 ≤ (s.m : ℝ) := by exact_mod_cast s.m_pos
  have hr : (s.N : ℝ) - d.j ≤ d.r := by
    by_cases hd : d.low
    · rw [d.r_low hd]
      exact (sub_le_self _ (by positivity)).trans <|
        s.N_le.trans (pow_le_pow_right₀ hm (by decide))
    · rw [d.r_high hd]
      exact le_add_of_nonneg_right (Real.log_nonneg hm)
  refine add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) ?_)
  exact (pow_le_pow_left₀ hk.le hr 2).trans (pow_le_pow_right₀ d.one_le_r (by decide))

variable {K : Type} [Field K] [NumberField K]
variable (Q : DigitPrime K)

/-- Log width of output `y`. -/
def outputWidth (m : ℕ) : ℝ :=
  ((m : ℝ) + extra m) * Q.c + 2 * Q.C + log 2

/-- Log width for the accumulator `w`. -/
def accWidth (s : Scale Q.q sa) (j : ℕ) : ℝ :=
  s.N * Q.c + slack s.m + credit s.N j

/-- Conditions ensuring that width bounds propagate. -/
structure Fits (D : ℕ) (s : Scale Q.q sa) : Prop where
  initial : outputWidth Q s.m ≤ accWidth Q s s.m
  step (d : Digit s) :
    exp (accWidth Q s d.j) +
      exp (d.j * Q.c + (if d.low then (s.m : ℝ) else 1) * (log d.R) ^ D) ≤
    exp (accWidth Q s (d.j + 1))

private lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : log x ≤ x :=
  (Real.log_le_sub_one_of_pos hx).trans (by linarith)

private lemma pow_div_fact_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (Nat.factorial n : ℝ) ≤ exp x := by
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hle : x ^ n / (Nat.factorial n : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), x ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)) hmem
  exact hle.trans (Real.sum_le_exp_of_nonneg hx (n + 1))

private lemma log_pow_le_fact_mul {y : ℝ} (hy : 1 ≤ y) (D : ℕ) :
    (log y) ^ D ≤ (Nat.factorial D : ℝ) * y := by
  have hlog : 0 ≤ log y := Real.log_nonneg hy
  have h1 := pow_div_fact_le_exp hlog D
  have hf : (0 : ℝ) < (Nat.factorial D : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos D)
  rw [div_le_iff₀ hf, Real.exp_log (by linarith), mul_comm] at h1
  exact h1

private lemma sqrt_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  apply Real.sqrt_le_sqrt
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma nat_eventually_ge_real (B : ℝ) : ∀ᶠ m : ℕ in atTop, B ≤ (m : ℝ) := by
  refine eventually_atTop.mpr ⟨⌈max 0 B⌉₊, fun m hm => ?_⟩
  have h1 : max 0 B ≤ (⌈max 0 B⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈max 0 B⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact (le_max_right 0 B).trans (h1.trans h2)

private lemma initial_estimate {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ m : ℕ, b ≤ m →
      ((m : ℝ) + extra m) * c + C ≤ (m : ℝ) * b ^ 2 * c := by
  refine eventually_atTop.mpr ⟨max 3 (|C| / c + 3), fun b hb m hm => ?_⟩
  have hb3 : 3 ≤ b := (le_max_left _ _).trans hb
  have hbC : |C| / c + 3 ≤ b := (le_max_right _ _).trans hb
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := hb3.trans hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
  have hex : (extra m : ℝ) ≤ (m : ℝ) := by
    have h1 : (extra m : ℝ) ≤ √(log (m : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
    have h2 : log (m : ℝ) ≤ (m : ℝ) := log_le_self_of_pos (by linarith)
    have h3 : √(log (m : ℝ)) ≤ √(m : ℝ) := Real.sqrt_le_sqrt h2
    have h4 : √(m : ℝ) ≤ (m : ℝ) := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
    exact h1.trans (h3.trans h4)
  have hC : C ≤ |C| := le_abs_self C
  have hCc : |C| ≤ c * (b - 3) := by
    have := (div_le_iff₀ hc).mp (by linarith : |C| / c ≤ b - 3)
    linarith
  have hsq : b ≤ b ^ 2 - 2 := by nlinarith
  have hmc : c ≤ (m : ℝ) * c := le_mul_of_one_le_left hc.le hm1
  nlinarith

private lemma high_polylog (D : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℝ, 1 ≤ k →
      (log ((k + log m) ^ 20)) ^ D + log (k ^ 2) ≤ c * k + slack m := by
  let M : ℝ := (160 : ℝ) ^ D * (Nat.factorial D : ℝ) + 1
  let B : ℝ := max (3 / c + 3) (max ((3 * M) ^ 2 + 1) (6 * max 0 (log (4 / c)) + 3))
  filter_upwards [nat_eventually_ge_real (exp (B ^ 4) + 1)] with m hm k hk
  have hB_pos : 3 ≤ B := by
    have hpos : 0 < 3 / c := div_pos (by norm_num) hc
    exact (by linarith : 3 ≤ 3 / c + 3).trans (le_max_left _ _)
  have hlogm : B ^ 4 ≤ log (m : ℝ) := by
    have h1 : exp (B ^ 4) ≤ (m : ℝ) := by linarith
    calc B ^ 4 = log (exp (B ^ 4)) := (Real.log_exp _).symm
      _ ≤ log (m : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hlogm_nn : 0 ≤ log (m : ℝ) := (by positivity : (0 : ℝ) ≤ B ^ 4).trans hlogm
  have hs_ge : B ≤ slack m := by
    unfold slack
    have h1 : B ^ 2 ≤ √(log (m : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ B ^ 2)]
      apply Real.sqrt_le_sqrt
      nlinarith
    rw [← Real.sqrt_sq (by linarith : 0 ≤ B)]
    exact Real.sqrt_le_sqrt h1
  let s := slack m
  change (log ((k + log (m : ℝ)) ^ 20)) ^ D + log (k ^ 2) ≤ c * k + s
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  let X := k + log (m : ℝ)
  have hX1 : 1 ≤ X := by dsimp [X]; linarith
  let r := √(√(√X))
  have hr1 : 1 ≤ r := by
    dsimp [r]
    have h1 : 1 ≤ √X := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hX1
    have h2 : 1 ≤ √(√X) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h2
  have hr8 : r ^ 8 = X := by
    dsimp [r]
    have h1 : r ^ 2 = √(√X) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (r ^ 2) ^ 2 = √X := by rw [h1]; exact Real.sq_sqrt (Real.sqrt_nonneg _)
    have h3 : ((r ^ 2) ^ 2) ^ 2 = X := by rw [h2]; exact Real.sq_sqrt (by linarith)
    ring_nf at h3 ⊢; exact h3
  have hterm1_M : (log (X ^ 20)) ^ D ≤ M * r := by
    have hlogX : log (X ^ 20) = 160 * log r := by
      rw [Real.log_pow, ← hr8, Real.log_pow]
      push_cast; ring
    rw [hlogX, mul_pow]
    have hfac := log_pow_le_fact_mul hr1 D
    have h160 : (0 : ℝ) ≤ (160 : ℝ) ^ D := by positivity
    calc (160 : ℝ) ^ D * (log r) ^ D ≤ (160 : ℝ) ^ D * ((Nat.factorial D : ℝ) * r) :=
          mul_le_mul_of_nonneg_left hfac h160
      _ ≤ M * r := by dsimp [M]; nlinarith
  have hr_ge_ss : √s ≤ r := by
    dsimp [r, s, slack]
    apply Real.sqrt_le_sqrt
    apply Real.sqrt_le_sqrt
    apply Real.sqrt_le_sqrt
    dsimp [X]; linarith
  have hss_ge_3M : 3 * M ≤ √s := by
    have hBM : (3 * M) ^ 2 ≤ s := by
      have : (3 * M) ^ 2 + 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have h3M_nn : 0 ≤ 3 * M := by dsimp [M]; positivity
    rw [← Real.sqrt_sq h3M_nn]
    exact Real.sqrt_le_sqrt hBM
  have hMr : M * r ≤ (1 / 3 : ℝ) * r ^ 2 := by
    have : 3 * M ≤ r := hss_ge_3M.trans hr_ge_ss
    nlinarith
  have hr2_split : r ^ 2 ≤ √(√k) + s := by
    have hr2 : r ^ 2 = √(√X) := Real.sq_sqrt (Real.sqrt_nonneg _)
    rw [hr2]
    have hsub1 : √X ≤ √k + √(log (m : ℝ)) := sqrt_add_le k (log (m : ℝ)) (by linarith) hlogm_nn
    have hsub2 : √(√X) ≤ √(√k + √(log (m : ℝ))) := Real.sqrt_le_sqrt hsub1
    exact hsub2.trans (sqrt_add_le (√k) (√(log (m : ℝ))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hssk : (1 / 3 : ℝ) * √(√k) ≤ (c / 2) * k + (1 / 3 : ℝ) * s := by
    have hk_sk : 1 ≤ √k := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk
    have hssk_le_sk : √(√k) ≤ √k := (Real.sqrt_le_left (Real.sqrt_nonneg k)).mpr (by nlinarith)
    by_cases hkc : 2 / c ≤ √k
    · have h1 : (2 / c) * √k ≤ √k * √k := mul_le_mul_of_nonneg_right hkc (Real.sqrt_nonneg k)
      rw [Real.mul_self_sqrt (by linarith)] at h1
      have h2 : 2 * √k ≤ k * c := (div_le_iff₀ hc).mp (by simpa [div_mul_eq_mul_div] using h1)
      linarith
    · have hkc' : √k < 2 / c := lt_of_not_ge hkc
      have h23 : 2 / c ≤ 3 / c := div_le_div_of_nonneg_right (by norm_num) hc.le
      have hs_c : 3 / c ≤ s := by
        have : 3 / c + 3 ≤ B := le_max_left _ _
        linarith
      have hck_nn : 0 ≤ (c / 2) * k := by positivity
      linarith
  have hterm2 : log (k ^ 2) ≤ (c / 2) * k + (1 / 3 : ℝ) * s := by
    have hk_pos : 0 < k := by linarith
    have hlk : log (k ^ 2) = 2 * log k := by rw [Real.log_pow]; push_cast; ring
    have hsplit : log k = log (4 / c) + log ((c / 4) * k) := by
      have h1 : 0 < 4 / c := by positivity
      have h2 : 0 < (c / 4) * k := by positivity
      rw [← Real.log_mul h1.ne' h2.ne']
      congr 1; field_simp
    have hub : log ((c / 4) * k) ≤ (c / 4) * k := log_le_self_of_pos (by positivity)
    have hs_log : 2 * log (4 / c) ≤ (1 / 3 : ℝ) * s := by
      have hB_log : 6 * max 0 (log (4 / c)) + 3 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
      have : log (4 / c) ≤ max 0 (log (4 / c)) := le_max_right _ _
      linarith
    linarith
  dsimp [X] at hterm1_M
  linarith

private lemma low_polylog (D J : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ b : ℝ in atTop, ∀ m k : ℝ, m = b ^ J → m * b ^ 2 ≤ 2 * k →
      m * (log (m ^ 100)) ^ D + log (k ^ 2) ≤ c * k := by
  let A : ℝ := (100 * (J : ℝ)) ^ D * (Nat.factorial D : ℝ) + 1
  let B0 : ℝ := max 3 (max (4 * A / c + 3) (4 * max 1 (2 * log (8 / c)) / c + 3))
  refine eventually_atTop.mpr ⟨B0, fun b hb m k hm hmk => ?_⟩
  have hb3 : 3 ≤ b := (le_max_left _ _).trans hb
  have hb1 : 1 ≤ b := by linarith
  have hm1 : 1 ≤ m := by rw [hm]; exact one_le_pow₀ hb1
  have hk1 : 1 ≤ k := by
    have : 1 * 3 ^ 2 ≤ m * b ^ 2 := mul_le_mul hm1 (pow_le_pow_left₀ (by norm_num) hb3 2) (by positivity) (by linarith)
    linarith
  have hterm1 : m * (log (m ^ 100)) ^ D ≤ (c / 2) * k := by
    have hlogm : log (m ^ 100) = (100 * (J : ℝ)) * log b := by
      rw [hm, Real.log_pow, Real.log_pow]; push_cast; ring
    rw [hlogm, mul_pow]
    have hfac := log_pow_le_fact_mul hb1 D
    have h100 : (0 : ℝ) ≤ (100 * (J : ℝ)) ^ D := by positivity
    have hAb : (100 * (J : ℝ)) ^ D * (log b) ^ D ≤ A * b := by
      calc (100 * (J : ℝ)) ^ D * (log b) ^ D ≤ (100 * (J : ℝ)) ^ D * ((Nat.factorial D : ℝ) * b) :=
            mul_le_mul_of_nonneg_left hfac h100
        _ ≤ A * b := by dsimp [A]; nlinarith
    have hbA : 4 * A / c ≤ b := by
      have : 4 * A / c + 3 ≤ B0 := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have hAb2 : A * b ≤ (c / 4) * b ^ 2 := by
      have := (div_le_iff₀ hc).mp hbA
      nlinarith
    have hmAb : m * ((100 * (J : ℝ)) ^ D * (log b) ^ D) ≤ (c / 4) * (m * b ^ 2) := by
      calc m * ((100 * (J : ℝ)) ^ D * (log b) ^ D) ≤ m * (A * b) := mul_le_mul_of_nonneg_left hAb (by linarith)
        _ ≤ m * ((c / 4) * b ^ 2) := mul_le_mul_of_nonneg_left hAb2 (by linarith)
        _ = (c / 4) * (m * b ^ 2) := by ring
    have hck : (c / 4) * (m * b ^ 2) ≤ (c / 2) * k := by
      have := mul_le_mul_of_nonneg_left hmk (by positivity : 0 ≤ c / 4)
      linarith
    exact hmAb.trans hck
  have hterm2 : log (k ^ 2) ≤ (c / 2) * k := by
    have hlk : log (k ^ 2) = 2 * log k := by rw [Real.log_pow]; push_cast; ring
    have hsplit : log k = log (8 / c) + log ((c / 8) * k) := by
      have h1 : 0 < 8 / c := by positivity
      have h2 : 0 < (c / 8) * k := by positivity
      rw [← Real.log_mul h1.ne' h2.ne']
      congr 1; field_simp
    have hub : log ((c / 8) * k) ≤ (c / 8) * k := log_le_self_of_pos (by positivity)
    let L := max 1 (2 * log (8 / c))
    have hbL : 4 * L / c ≤ b := by
      have : 4 * L / c + 3 ≤ B0 := (le_max_right _ _).trans (le_max_right _ _)
      linarith
    have hLb : 4 * L ≤ b * c := (div_le_iff₀ hc).mp hbL
    have hkb : b ≤ k := by
      have : m * (b * b) ≤ 2 * k := by simpa [sq] using hmk
      nlinarith
    have hLk : L ≤ (c / 4) * k := by nlinarith
    have hlogL : 2 * log (8 / c) ≤ L := le_max_right _ _
    linarith
  linarith

/-- At large scales the accumulator growth schedule can afford each digit. -/
lemma eventually_fits (D : ℕ) :
    ∀ᶠ s in Scale.large Q.q sa, Fits Q D s := by
  filter_upwards [
    Scale.tendsto_b_real.eventually (initial_estimate Q.c_pos (2 * Q.C + log 2)),
    Scale.tendsto_b_real.eventually (low_polylog D sa.J Q.c_pos),
    Scale.tendsto_m.eventually (high_polylog D Q.c_pos)] with s hi hl hh
  constructor
  · apply le_trans _ (le_add_of_nonneg_right (credit_nonneg s.m_le_N))
    apply le_trans _ (le_add_of_nonneg_right (slack_nonneg _))
    rw [outputWidth, add_assoc, Scale.N]
    push_cast
    exact hi _ (by exact_mod_cast s.b_le_m)
  intro d
  apply add_exp_le d.lt
  rw [add_assoc, ← le_sub_iff_add_le', add_sub_right_comm, ← sub_mul, mul_comm _ Q.c]
  by_cases hd : d.low
  · rw [ite_eq_left hd, d.R_low hd]
    apply le_trans _ (le_add_of_nonneg_right (slack_nonneg _))
    apply hl _ _ (by exact_mod_cast s.m_eq)
    have : 2 * (d.j : ℝ) < s.N := by exact_mod_cast hd
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← Scale.N]
    linarith
  · rw [ite_eq_right hd, one_mul, Digit.R, d.r_high hd]
    exact hh _ (by rw [le_sub_iff_add_le, add_comm]; exact_mod_cast d.lt)

private lemma outputWidth_aux {qc qC C : ℝ} (hq : 0 < qc) (h : qc < C) :
    ∀ᶠ m : ℕ in atTop, (extra m : ℝ) * qc + (2 * qC + log 2) ≤ C * √(log m) := by
  let δ := C - qc
  have hδ : 0 < δ := sub_pos.mpr h
  let K := max 0 (2 * qC + log 2)
  let T := K / δ + 1
  filter_upwards [nat_eventually_ge_real (exp (T ^ 2) + 1)] with m hm
  have hT_nn : 0 ≤ T := by dsimp [T, K]; positivity
  have hlogm : T ^ 2 ≤ log (m : ℝ) := by
    have h1 : exp (T ^ 2) ≤ (m : ℝ) := by linarith
    calc T ^ 2 = log (exp (T ^ 2)) := (Real.log_exp _).symm
      _ ≤ log (m : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hsq : T ≤ √(log (m : ℝ)) := by
    rw [← Real.sqrt_sq hT_nn]
    exact Real.sqrt_le_sqrt hlogm
  have hex : (extra m : ℝ) * qc ≤ √(log (m : ℝ)) * qc :=
    mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _)) hq.le
  have hKd : K ≤ δ * T := by
    have : K / δ ≤ T := by dsimp [T]; linarith
    have := (div_le_iff₀ hδ).mp this
    linarith
  have hKsq : 2 * qC + log 2 ≤ δ * √(log (m : ℝ)) := by
    have h1 : 2 * qC + log 2 ≤ K := le_max_right _ _
    have h2 : δ * T ≤ δ * √(log (m : ℝ)) := mul_le_mul_of_nonneg_left hsq hδ.le
    exact h1.trans (hKd.trans h2)
  dsimp [δ] at hKsq
  linarith

lemma eventually_outputWidth_le {C : ℝ} (h : Q.c < C) :
    ∀ᶠ m : ℕ in atTop, outputWidth Q m ≤ m * Q.c + C * √(log m) := by
  simp only [outputWidth, add_mul, add_assoc, add_le_add_iff_left]
  exact outputWidth_aux Q.c_pos h

/-- Extra digits pay for the final carry (and any bounded losses). -/
lemma eventually_extra_dominates (r t : ℝ) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ m : ℕ in atTop, r + t * slack m ≤ v * extra m := by
  let S : ℝ := max 2 ((|t| + |r + v| + 1) / v + 2)
  filter_upwards [nat_eventually_ge_real (exp (S ^ 4) + 1)] with m hm
  have hS2 : 2 ≤ S := le_max_left _ _
  have hlogm : S ^ 4 ≤ log (m : ℝ) := by
    have h1 : exp (S ^ 4) ≤ (m : ℝ) := by linarith
    calc S ^ 4 = log (exp (S ^ 4)) := (Real.log_exp _).symm
      _ ≤ log (m : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hs_ge : S ≤ slack m := by
    unfold slack
    have h1 : S ^ 2 ≤ √(log (m : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ S ^ 2)]
      apply Real.sqrt_le_sqrt
      nlinarith
    rw [← Real.sqrt_sq (by linarith : 0 ≤ S)]
    exact Real.sqrt_le_sqrt h1
  let s := slack m
  change r + t * s ≤ v * (extra m : ℝ)
  have hs2_eq : s ^ 2 = √(log (m : ℝ)) := by
    dsimp [s, slack]
    exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hex : s ^ 2 - 1 ≤ (extra m : ℝ) := by
    unfold extra
    rw [hs2_eq]
    have := Nat.lt_floor_add_one (√(log (m : ℝ)))
    linarith
  have hv_ex : v * (s ^ 2 - 1) ≤ v * (extra m : ℝ) :=
    mul_le_mul_of_nonneg_left hex hv.le
  have hSv : |t| + |r + v| + 1 ≤ v * S := by
    have : (|t| + |r + v| + 1) / v ≤ S := by
      have := le_max_right 2 ((|t| + |r + v| + 1) / v + 2)
      linarith
    have := (div_le_iff₀ hv).mp this
    linarith
  have hts : t * s ≤ |t| * s := mul_le_mul_of_nonneg_right (le_abs_self t) (by linarith)
  have hrv : r + v ≤ |r + v| := le_abs_self _
  have hrv_s : |r + v| ≤ |r + v| * s := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  have hvs : (|t| + |r + v| + 1) * s ≤ v * s ^ 2 := by
    have : |t| + |r + v| + 1 ≤ v * s := hSv.trans (mul_le_mul_of_nonneg_left hs_ge hv.le)
    nlinarith
  linarith

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
