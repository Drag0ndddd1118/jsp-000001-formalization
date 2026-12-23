module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Coord
import OAI.NumberTheory.Transcendence.Arith.Scl

set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 500000

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits

/-! Fixed-length signed integer binary expansion via
`finFunctionFinEquiv`. We expand positive and negative parts separately.
-/

private def digit (n x : ℕ) : Fin n → Fin 2 :=
  finFunctionFinEquiv.symm ⟨x % 2 ^ n, Nat.mod_lt _ (by positivity)⟩

private theorem sum_digit {n x : ℕ} (hx : x < 2 ^ n) :
    ∑ i : Fin n, ((digit n x i).val : ℤ) * 2 ^ i.val = x := by
  have h : ∑ i : Fin n, (digit n x i).val * 2 ^ i.val = x := by
    rw [← finFunctionFinEquiv_apply, digit, Equiv.apply_symm_apply]
    exact Nat.mod_eq_of_lt hx
  exact_mod_cast h

private def signedDigit {n : ℕ} (x : ℤ) (i : Bool × Fin n) : Fin 2 :=
  digit n (if i.1 then x.toNat else (-x).toNat) i.2

private def coeff {n : ℕ} (i : Bool × Fin n) : ℤ :=
  if i.1 then 2 ^ i.2.val else -(2 ^ i.2.val)

private theorem coeff_abs {n : ℕ} (i : Bool × Fin n) : |coeff i| ≤ 2 ^ n := by
  have h : |coeff i| = 2 ^ i.2.val := by
    unfold coeff
    split <;> simp
  rw [h]
  exact pow_le_pow_right₀ (by norm_num) i.2.isLt.le

private theorem sum_signedDigit {n : ℕ} (x : ℤ) (hx : |x| < 2 ^ n) :
    ∑ i : Bool × Fin n, ((signedDigit x i).val : ℤ) * coeff i = x := by
  rw [abs_lt] at hx
  have hp : x.toNat < 2 ^ n := by
    have : (x.toNat : ℤ) < 2 ^ n := by omega
    exact_mod_cast this
  have hn : (-x).toNat < 2 ^ n := by
    have : ((-x).toNat : ℤ) < 2 ^ n := by omega
    exact_mod_cast this
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [signedDigit, coeff, ↓reduceIte, Bool.false_eq_true, mul_neg, Finset.sum_neg_distrib,
    sum_digit hp, sum_digit hn]
  omega

open Module

private theorem sum_signedDigit_basis {I R : Type*} [Fintype I] [CommRing R]
    (b : Basis I ℤ R) (n : ℕ) (x : R) (hx : ∀ i, |b.repr x i| < 2 ^ n) :
    (∑ i : I × Bool × Fin n, coeff i.2 * b i.1 *
      (signedDigit (b.repr x i.1) i.2).val) = x := by
  refine Eq.trans ?_ (b.sum_repr x)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  conv_rhs => rw [← sum_signedDigit _ (hx i)]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  ring

open NumberField Filter Real

public section

/-- Uniform bit decomposition at log-width bound `B`. -/
structure Expansion (K : Type) [Field K] [NumberField K] (B : ℕ) where
  Idx : Type
  [fintype : Fintype Idx]
  bit : Idx → 𝓞 K → 𝓞 K
  c : Idx → 𝓞 K
  bits (i x) : bit i x = 0 ∨ bit i x = 1
  card_le : Fintype.card Idx ≤ B ^ 3
  rep (x : 𝓞 K) (hx : WidthLE x B) : ∑ i, c i * bit i x = x
  width (i) : WidthLE (c i) ((B : ℝ) ^ 2)

attribute [instance] Expansion.fintype

/-- Existence of uniform bit expansions in any number field. -/
theorem expansion (K : Type) [Field K] [NumberField K] :
    ∀ᶠ B in atTop, Nonempty (Expansion K B) := by
  classical
  let I := Free.ChooseBasisIndex ℤ (𝓞 K)
  let b : Basis I ℤ (𝓞 K) := RingOfIntegers.basis K
  let C := widthCoordCost K
  have h : ∀ᶠ B : ℕ in atTop, exp (B + C) < 2 ^ (4 * B) ∧
      Fintype.card I * (2 * (4 * B)) ≤ B ^ 3 ∧
      2 ^ (4 * B) ≤ exp ((B : ℝ) ^ 2 - C) := by
    exact (
Transcendence.Shared.GenericPoint.Internal.enter
  (Transcendence.Shared.GenericPoint.Internal.Event.merge Transcendence.Shared.GenericPoint.Internal.Event.empty
    (Transcendence.Shared.GenericPoint.Internal.Event.merge
      (Transcendence.Shared.GenericPoint.Internal.Event.merge
        (Transcendence.Shared.GenericPoint.Internal.Event.merge
          (Transcendence.Shared.GenericPoint.Internal.Event.merge
            (Transcendence.Shared.GenericPoint.Internal.Event.mk
              (fun (i : ℕ) ↦
                Transcendence.Arith.Scl.Asym.Wide false
                  (Transcendence.Arith.Scl.Asym.envelope (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ))
                    (Transcendence.Arith.Scl.Asym.envelope
                      (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
                      (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) C)))
                  (nat_lit 3) (↑i : ℝ))
              (Transcendence.Arith.Scl.Asym.natTop false
                (Transcendence.Arith.Scl.Asym.envelope (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ))
                  (Transcendence.Arith.Scl.Asym.envelope (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
                    (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) C)))
                (nat_lit 3) ℕ atTop (fun (x : ℕ) ↦ x) (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop)))
            (Transcendence.Shared.GenericPoint.Internal.Event.mk
              (fun (i : ℕ) ↦
                Transcendence.Arith.Scl.Asym.Wide true
                  (Transcendence.Arith.Scl.Asym.envelope (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ))
                    (Transcendence.Arith.Scl.Asym.envelope
                      (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
                      (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                        (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card I) : ℝ)))))
                  (nat_lit 3) (↑i : ℝ))
              (Transcendence.Arith.Scl.Asym.natTop true
                (Transcendence.Arith.Scl.Asym.envelope (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ))
                  (Transcendence.Arith.Scl.Asym.envelope (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
                    (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                      (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card I) : ℝ)))))
                (nat_lit 3) ℕ atTop (fun (x : ℕ) ↦ x) (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))))
          (Transcendence.Shared.GenericPoint.Internal.Event.merge
            (Transcendence.Shared.GenericPoint.Internal.Event.mk
              (fun (i : ℕ) ↦
                Transcendence.Arith.Scl.Asym.Wide false
                  (Transcendence.Arith.Scl.Asym.envelope
                    (Transcendence.Arith.Scl.Asym.envelope
                      (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ))
                      (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ)))
                    (Transcendence.Arith.Scl.Asym.envelope (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) C)
                      (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                        (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))))
                  (nat_lit 3) (↑i : ℝ))
              (Transcendence.Arith.Scl.Asym.natTop false
                (Transcendence.Arith.Scl.Asym.envelope
                  (Transcendence.Arith.Scl.Asym.envelope (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ))
                    (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ)))
                  (Transcendence.Arith.Scl.Asym.envelope (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) C)
                    (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))))
                (nat_lit 3) ℕ atTop (fun (x : ℕ) ↦ x) (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop)))
            Transcendence.Shared.GenericPoint.Internal.Event.empty))
        (Transcendence.Shared.GenericPoint.Internal.Event.merge
          (Transcendence.Shared.GenericPoint.Internal.Event.merge Transcendence.Shared.GenericPoint.Internal.Event.empty
            Transcendence.Shared.GenericPoint.Internal.Event.empty)
          (Transcendence.Shared.GenericPoint.Internal.Event.merge Transcendence.Shared.GenericPoint.Internal.Event.empty
            Transcendence.Shared.GenericPoint.Internal.Event.empty)))
      (Transcendence.Shared.GenericPoint.Internal.Event.merge
        (Transcendence.Shared.GenericPoint.Internal.Event.merge
          (Transcendence.Shared.GenericPoint.Internal.Event.merge Transcendence.Shared.GenericPoint.Internal.Event.empty
            Transcendence.Shared.GenericPoint.Internal.Event.empty)
          (Transcendence.Shared.GenericPoint.Internal.Event.merge Transcendence.Shared.GenericPoint.Internal.Event.empty
            Transcendence.Shared.GenericPoint.Internal.Event.empty))
        (Transcendence.Shared.GenericPoint.Internal.Event.merge
          (Transcendence.Shared.GenericPoint.Internal.Event.merge Transcendence.Shared.GenericPoint.Internal.Event.empty
            Transcendence.Shared.GenericPoint.Internal.Event.empty)
          (Transcendence.Shared.GenericPoint.Internal.Event.merge Transcendence.Shared.GenericPoint.Internal.Event.empty
            Transcendence.Shared.GenericPoint.Internal.Event.empty)))))
  fun (i : ℕ)
    (genericMarker :
      Transcendence.Shared.GenericPoint.Internal.At
        (Transcendence.Shared.GenericPoint.Internal.Event.merge Transcendence.Shared.GenericPoint.Internal.Event.empty
          (Transcendence.Shared.GenericPoint.Internal.Event.merge
            (Transcendence.Shared.GenericPoint.Internal.Event.merge
              (Transcendence.Shared.GenericPoint.Internal.Event.merge
                (Transcendence.Shared.GenericPoint.Internal.Event.merge
                  (Transcendence.Shared.GenericPoint.Internal.Event.mk
                    (fun (i : ℕ) ↦
                      Transcendence.Arith.Scl.Asym.Wide false
                        (Transcendence.Arith.Scl.Asym.envelope
                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ))
                          (Transcendence.Arith.Scl.Asym.envelope
                            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
                            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) C)))
                        (nat_lit 3) (↑i : ℝ))
                    (Transcendence.Arith.Scl.Asym.natTop false
                      (Transcendence.Arith.Scl.Asym.envelope
                        (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ))
                        (Transcendence.Arith.Scl.Asym.envelope
                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) C)))
                      (nat_lit 3) ℕ atTop (fun (x : ℕ) ↦ x) (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop)))
                  (Transcendence.Shared.GenericPoint.Internal.Event.mk
                    (fun (i : ℕ) ↦
                      Transcendence.Arith.Scl.Asym.Wide true
                        (Transcendence.Arith.Scl.Asym.envelope
                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ))
                          (Transcendence.Arith.Scl.Asym.envelope
                            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
                            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                              (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card I) : ℝ)))))
                        (nat_lit 3) (↑i : ℝ))
                    (Transcendence.Arith.Scl.Asym.natTop true
                      (Transcendence.Arith.Scl.Asym.envelope
                        (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ))
                        (Transcendence.Arith.Scl.Asym.envelope
                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                            (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card I) : ℝ)))))
                      (nat_lit 3) ℕ atTop (fun (x : ℕ) ↦ x) (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))))
                (Transcendence.Shared.GenericPoint.Internal.Event.merge
                  (Transcendence.Shared.GenericPoint.Internal.Event.mk
                    (fun (i : ℕ) ↦
                      Transcendence.Arith.Scl.Asym.Wide false
                        (Transcendence.Arith.Scl.Asym.envelope
                          (Transcendence.Arith.Scl.Asym.envelope
                            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ))
                            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ)))
                          (Transcendence.Arith.Scl.Asym.envelope
                            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) C)
                            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                              (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))))
                        (nat_lit 3) (↑i : ℝ))
                    (Transcendence.Arith.Scl.Asym.natTop false
                      (Transcendence.Arith.Scl.Asym.envelope
                        (Transcendence.Arith.Scl.Asym.envelope
                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ))
                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ)))
                        (Transcendence.Arith.Scl.Asym.envelope (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) C)
                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                            (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))))
                      (nat_lit 3) ℕ atTop (fun (x : ℕ) ↦ x) (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop)))
                  Transcendence.Shared.GenericPoint.Internal.Event.empty))
              (Transcendence.Shared.GenericPoint.Internal.Event.merge
                (Transcendence.Shared.GenericPoint.Internal.Event.merge
                  Transcendence.Shared.GenericPoint.Internal.Event.empty
                  Transcendence.Shared.GenericPoint.Internal.Event.empty)
                (Transcendence.Shared.GenericPoint.Internal.Event.merge
                  Transcendence.Shared.GenericPoint.Internal.Event.empty
                  Transcendence.Shared.GenericPoint.Internal.Event.empty)))
            (Transcendence.Shared.GenericPoint.Internal.Event.merge
              (Transcendence.Shared.GenericPoint.Internal.Event.merge
                (Transcendence.Shared.GenericPoint.Internal.Event.merge
                  Transcendence.Shared.GenericPoint.Internal.Event.empty
                  Transcendence.Shared.GenericPoint.Internal.Event.empty)
                (Transcendence.Shared.GenericPoint.Internal.Event.merge
                  Transcendence.Shared.GenericPoint.Internal.Event.empty
                  Transcendence.Shared.GenericPoint.Internal.Event.empty))
              (Transcendence.Shared.GenericPoint.Internal.Event.merge
                (Transcendence.Shared.GenericPoint.Internal.Event.merge
                  Transcendence.Shared.GenericPoint.Internal.Event.empty
                  Transcendence.Shared.GenericPoint.Internal.Event.empty)
                (Transcendence.Shared.GenericPoint.Internal.Event.merge
                  Transcendence.Shared.GenericPoint.Internal.Event.empty
                  Transcendence.Shared.GenericPoint.Internal.Event.empty)))))
        i) ↦
  And.intro
    (Classical.byContradiction fun (h : ¬rexp ((↑i : ℝ) + C) < (2 : ℝ) ^ ((4 : ℕ) * i)) ↦
      let _p0 :=
        Transcendence.Arith.Scl.Asym.envelope (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) C);
      let _p1 :=
        Transcendence.Arith.Scl.Asym.envelope (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ)) _p0;
      let _p2 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ)
          (Transcendence.Arith.Scl.Pack.nilB (nat_lit 95823514524936271316354006371816959967232000));
      let _p3 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (1 : ℝ)) _p2;
      let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p3;
      let _p5 := Transcendence.Arith.Scl.Pack.Slots.cons _p1 _p4;
      let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (↑i : ℝ) _p5;
      let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)) _p6;
      let _p8 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))) _p7;
      let _p9 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L false
            (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
          _p8;
      let _p10 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((2 : ℝ) ^ ((4 : ℕ) * i))) _p9;
      let _p11 :=
        Transcendence.Arith.Scl.Pack.Slots.cons ((↑((4 : ℕ) * i) : ℝ) * Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
          _p10;
      let _p12 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (rexp ((↑i : ℝ) + C))) _p11;
      let _p13 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑i : ℝ) + C) _p12;
      let _p14 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))) _p13;
      let _p15 := Transcendence.Arith.Scl.Pack.Slots.cons C _p14;
      let _p16 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑i : ℝ))) _p15;
      let _p17 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ)) _p16;
      let _p18 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ))) _p17;
      let _p19 := Transcendence.Arith.Scl.Pack.full _p18;
      let _p20 := Transcendence.Arith.Scl.Pack.tail _p19;
      let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
      let _p22 := Transcendence.Arith.Scl.Pack.tail _p21;
      let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
      let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
      let _p25 := Transcendence.Arith.Scl.Pack.tail _p24;
      let _p26 := Transcendence.Arith.Scl.Pack.tail _p25;
      let _p27 := Transcendence.Arith.Scl.Pack.tail _p26;
      let _p28 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
      let _p29 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p28;
      let _p30 := Transcendence.Arith.Scl.Pack.full _p29;
      let _p31 := Transcendence.Arith.Scl.Pack.tail _p30;
      let _p32 := Transcendence.Arith.Scl.Pack.tail _p27;
      let _p33 := Transcendence.Arith.Scl.Pack.tail _p32;
      let _p34 := Transcendence.Arith.Scl.Pack.tail _p33;
      let _p35 := Transcendence.Arith.Scl.Pack.tail _p34;
      let _p36 := Transcendence.Arith.Scl.Pack.tail _p35;
      let _p37 := Transcendence.Arith.Scl.Pack.tail _p36;
      let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
      let _p39 := Transcendence.Arith.Scl.Pack.tail _p38;
      let _p40 := Transcendence.Arith.Scl.Pack.atomP _p39;
      let _p41 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4194308));
      let _p42 := Transcendence.Arith.Scl.Pack.Slots.cons _p1 _p41;
      let _p43 := Transcendence.Arith.Scl.Pack.full _p42;
      let _p44 := Transcendence.Arith.Scl.Pack.tail _p43;
      let _p45 := Transcendence.Arith.Scl.Pack.atomP _p33;
      let _p46 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 676));
      let _p47 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p46;
      let _p48 := Transcendence.Arith.Scl.Pack.full _p47;
      let _p49 := Transcendence.Arith.Scl.Pack.tail _p48;
      let _p50 := Transcendence.Arith.Scl.Pack.atomP _p20;
      let _p51 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1352));
      let _p52 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p51;
      let _p53 := Transcendence.Arith.Scl.Pack.full _p52;
      let _p54 := Transcendence.Arith.Scl.Pack.tail _p53;
      let _p55 := Transcendence.Arith.Scl.Pack.atomP _p54;
      let _p56 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 83888720));
      let _p57 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (1 : ℝ)) _p56;
      let _p58 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p57;
      let _p59 :=
        Transcendence.Arith.Scl.Pack.Slots.cons
          (Transcendence.Arith.Scl.Rules.L false
            (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
          _p58;
      let _p60 := Transcendence.Arith.Scl.Pack.full _p59;
      let _p61 := Transcendence.Arith.Scl.Pack.tail _p60;
      let _p62 := Transcendence.Arith.Scl.Pack.tail _p61;
      let _p63 := Transcendence.Arith.Scl.Pack.tail _p62;
      let _p64 := Transcendence.Arith.Scl.Pack.atomP _p63;
      let _p65 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 680));
      let _p66 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p65;
      let _p67 := Transcendence.Arith.Scl.Pack.full _p66;
      let _p68 := Transcendence.Arith.Scl.Pack.tail _p67;
      let _p69 :=
        Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12582916));
      let _p70 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p69;
      let _p71 := Transcendence.Arith.Scl.Pack.Slots.cons _p1 _p70;
      let _p72 := Transcendence.Arith.Scl.Pack.full _p71;
      let _p73 := Transcendence.Arith.Scl.Pack.tail _p72;
      let _p74 := Transcendence.Arith.Scl.Pack.tail _p73;
      Transcendence.Arith.Scl.Pack.finish
        (Transcendence.Arith.Scl.Pack.sum
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 118541097369599)
                  (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L false ((2 : ℝ) ^ ((4 : ℕ) * i)))
                    (Transcendence.Arith.Scl.Rules.L false (rexp ((↑i : ℝ) + C)))
                    (Transcendence.Arith.Scl.Pack.atomM _p27) (Transcendence.Arith.Scl.Pack.atomP _p25)
                    (Transcendence.Arith.Scl.liftLe false ((2 : ℝ) ^ ((4 : ℕ) * i)) (rexp ((↑i : ℝ) + C))
                      (Transcendence.Arith.Scl.Asym.realNLt (rexp ((↑i : ℝ) + C)) ((2 : ℝ) ^ ((4 : ℕ) * i)) h)
                      ((Transcendence.Arith.Scl.Rules.pow_rules false (2 : ℝ) ((4 : ℕ) * i)).2.1
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero (2 : ℝ)
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p29))
                          (Transcendence.Arith.Scl.Pack.atomM _p30) (nat_lit 0)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                              (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p29))
                                (Transcendence.Arith.Scl.Pack.atomP _p31) Transcendence.Arith.Scl.Rules.one_rule))
                            (Transcendence.Arith.Scl.Pack.ofEqRev
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                (Transcendence.Arith.Scl.Pack.atomM _p31))
                              (Transcendence.Arith.Scl.Pack.atomP _p30)
                              (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                                (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))
                          (Eq.refl true))))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 23955878631234067807011008280542273176862719)
                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p18)) _p40
                    Transcendence.Arith.Scl.Rules.one_rule)))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 19815838360430182399)
                  (Transcendence.Arith.Scl.Pack.ofEqRev Transcendence.Arith.Scl.RealTerm.zero
                    (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p18))
                    (Transcendence.Arith.Scl.Pack.atomP _p38) (Transcendence.Arith.Scl.Rules.log_one_rule false)))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 198158383604301823)
                  (Transcendence.Arith.Scl.Pack.ofLT
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (1 : ℝ))
                    (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 100)
                      (Transcendence.Arith.Scl.Pack.atomM _p37))
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 70) _p40)
                    Transcendence.Arith.Scl.Rules.log_two_false.2))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 113049599)
                  (Transcendence.Arith.Scl.Pack.ofLT _p1
                    (Transcendence.Arith.Scl.Rules.L false
                      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                    (Transcendence.Arith.Scl.Pack.atomM _p36) (Transcendence.Arith.Scl.Pack.atomP _p32)
                    (Transcendence.Arith.Scl.Asym.wideHead false _p1 (nat_lit 0)
                      (Transcendence.Arith.Scl.Rules.L false
                        (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                      (Transcendence.Arith.Scl.Asym.wideTail false _p1 (nat_lit 0)
                        (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                        (Transcendence.Arith.Scl.Asym.wideTail false _p1 (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                          (Transcendence.Arith.Scl.Asym.wideTail false _p1 (nat_lit 2) (↑i : ℝ)
                            (id
                              (Transcendence.Shared.GenericPoint.Internal.here
                                (Transcendence.Arith.Scl.Asym.natTop false _p1 (nat_lit 3) ℕ atTop (fun (x : ℕ) ↦ x)
                                  (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                i genericMarker.1.2.1.1.1.1))))))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 118541097369599)
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    ((↑((4 : ℕ) * i) : ℝ) * Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                    (Transcendence.Arith.Scl.Rules.L false ((2 : ℝ) ^ ((4 : ℕ) * i)))
                    (Transcendence.Arith.Scl.Pack.atomM _p26) (Transcendence.Arith.Scl.Pack.atomP _p27)
                    (Transcendence.Arith.Scl.Rules.pow_rules false (2 : ℝ) ((4 : ℕ) * i)).2.2.1)))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 118541097369599)
                  (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L false (rexp ((↑i : ℝ) + C)))
                    ((↑i : ℝ) + C) (Transcendence.Arith.Scl.Pack.atomM _p25) (Transcendence.Arith.Scl.Pack.atomP _p24)
                    (Transcendence.Arith.Scl.Rules.exp_false ((↑i : ℝ) + C)).2))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 118541097369599)
                    (Transcendence.Arith.Scl.Pack.ofEq ((↑i : ℝ) + C) (Transcendence.Arith.Scl.RealTerm.add (↑i : ℝ) C)
                      (Transcendence.Arith.Scl.Pack.atomM _p24)
                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p35)
                        (Transcendence.Arith.Scl.Pack.atomP _p22))
                      (Transcendence.Arith.Scl.Rules.add_rule (↑i : ℝ) C)))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 118541097369599)
                    (Transcendence.Arith.Scl.Pack.ofEqRev
                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑i : ℝ)))
                      ((↑((4 : ℕ) * i) : ℝ) * Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                      (Transcendence.Arith.Scl.Pack.atomM _p21) (Transcendence.Arith.Scl.Pack.atomP _p26)
                      (Transcendence.Arith.Scl.Monomial.Proof.dist (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                        (↑((4 : ℕ) * i) : ℝ) ((↑(4 : ℕ) : ℝ) * (↑i : ℝ))
                        ((↑((4 : ℕ) * i) : ℝ) * Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑i : ℝ)))
                        (Transcendence.Arith.Scl.Monomial.Proof.join
                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑((4 : ℕ) * i) : ℝ))
                          ((↑((4 : ℕ) * i) : ℝ) * Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ)))
                          (Transcendence.Arith.Scl.Monomial.Proof.merge (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                            (↑((4 : ℕ) * i) : ℝ) (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (1 : ℝ))
                            ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ))
                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ)))
                            (Transcendence.Arith.Scl.Monomial.Proof.single
                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                            (Transcendence.Arith.Scl.Monomial.Proof.single (↑((4 : ℕ) * i) : ℝ))
                            (Transcendence.Arith.Scl.Monomial.Proof.takeL
                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (1 : ℝ) ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ))
                              ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ))
                              (Transcendence.Arith.Scl.Monomial.Proof.left ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ)))))
                          (Transcendence.Arith.Scl.Monomial.Proof.merge (↑((4 : ℕ) * i) : ℝ)
                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ))
                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (1 : ℝ))
                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ)))
                            (Transcendence.Arith.Scl.Monomial.Proof.single (↑((4 : ℕ) * i) : ℝ))
                            (Transcendence.Arith.Scl.Monomial.Proof.single
                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                            (Transcendence.Arith.Scl.Monomial.Proof.takeR
                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ)) (1 : ℝ)
                              ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ))
                              (Transcendence.Arith.Scl.Monomial.Proof.right ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ))))))
                        (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑i : ℝ))))
                        (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) i))))))))
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 118541097369599)
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ)))
                    (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑i : ℝ)))
                    (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ))
                      (nat_lit 4) (Transcendence.Arith.Scl.Pack.atomM _p20))
                    (Transcendence.Arith.Scl.Pack.atomP _p21)
                    (Transcendence.Arith.Scl.Monomial.Proof.dist (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                      ((↑(4 : ℕ) : ℝ) * (↑i : ℝ)) (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑i : ℝ))
                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑i : ℝ)))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ)))
                      (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑i : ℝ))))
                      (Transcendence.Arith.Scl.Monomial.Proof.scale (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                        (nat_lit 4) (↑i : ℝ) (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ))
                        (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ))))
                      (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑i : ℝ)) (↑i : ℝ) false (nat_lit 4)
                        (nat_lit 0)
                        (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑i : ℝ) false (nat_lit 4) (nat_lit 1)
                          (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ)))))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 113049599)
                  (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) C) _p1
                    (Transcendence.Arith.Scl.Pack.scaleM C (nat_lit 1048576) (Transcendence.Arith.Scl.Pack.atomM _p22))
                    (Transcendence.Arith.Scl.Pack.atomP _p36)
                    (Transcendence.Arith.Scl.Asym.costSpecs _p1 (nat_lit 1048576) C
                        (Transcendence.Arith.Scl.Asym.envelopeRight _p1
                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) C)
                          (Transcendence.Arith.Scl.Asym.envelopeRight _p1
                            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ)) _p0
                            (Transcendence.Arith.Scl.RealTerm.reflex _p1)))).1)))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 19815838360430182399)
                  (Transcendence.Arith.Scl.Pack.ofLT
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                    (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)))
                    (Transcendence.Arith.Scl.Pack.scaleM
                      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                      (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p33))
                    (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p34)
                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p40))
                    ((Transcendence.Arith.Scl.Rules.log_rules false
                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))).2.1
                      (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                        (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero _p1
                          (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                          (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero _p1
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero _p1
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p42))
                              (Transcendence.Arith.Scl.Pack.atomM _p43) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p42))
                                    (Transcendence.Arith.Scl.Pack.atomP _p44) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofLE
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)) _p1
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048576)
                                    (Transcendence.Arith.Scl.Pack.atomM _p44))
                                  (Transcendence.Arith.Scl.Pack.atomP _p43)
                                  (Transcendence.Arith.Scl.Asym.costSpecs _p1 (nat_lit 1048576) (1 : ℝ)
                                      (Transcendence.Arith.Scl.Asym.envelopeLeft _p1
                                        (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ)) _p0
                                        (Transcendence.Arith.Scl.RealTerm.reflex _p1))).1))
                              (Eq.refl true)))
                          (Transcendence.Arith.Scl.Asym.wideHead false _p1 (nat_lit 2)
                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                            (Transcendence.Arith.Scl.Asym.wideTail false _p1 (nat_lit 2) (↑i : ℝ)
                              (id
                                (Transcendence.Shared.GenericPoint.Internal.here
                                  (Transcendence.Arith.Scl.Asym.natTop false _p1 (nat_lit 3) ℕ atTop (fun (x : ℕ) ↦ x)
                                    (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                  i genericMarker.1.2.1.1.1.1)))))))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1724)
                  (Transcendence.Arith.Scl.Pack.ofLT
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                      (Transcendence.Arith.Scl.Rules.L false
                        (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))))
                    (Transcendence.Arith.Scl.RealTerm.add
                      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)))
                    (Transcendence.Arith.Scl.Pack.scaleM
                      (Transcendence.Arith.Scl.Rules.L false
                        (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                      (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p32))
                    (Transcendence.Arith.Scl.Pack.addP _p45
                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p40))
                    ((Transcendence.Arith.Scl.Rules.log_rules false
                            (Transcendence.Arith.Scl.Rules.L false
                              (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))).2.1
                      (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                        (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero _p1
                          (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                          (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero _p1
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero _p1
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p42))
                              (Transcendence.Arith.Scl.Pack.atomM _p43) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p42))
                                    (Transcendence.Arith.Scl.Pack.atomP _p44) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofLE
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)) _p1
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048576)
                                    (Transcendence.Arith.Scl.Pack.atomM _p44))
                                  (Transcendence.Arith.Scl.Pack.atomP _p43)
                                  (Transcendence.Arith.Scl.Asym.costSpecs _p1 (nat_lit 1048576) (1 : ℝ)
                                      (Transcendence.Arith.Scl.Asym.envelopeLeft _p1
                                        (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ)) _p0
                                        (Transcendence.Arith.Scl.RealTerm.reflex _p1))).1))
                              (Eq.refl true)))
                          (Transcendence.Arith.Scl.Asym.wideHead false _p1 (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                            (Transcendence.Arith.Scl.Asym.wideTail false _p1 (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                              (Transcendence.Arith.Scl.Asym.wideTail false _p1 (nat_lit 2) (↑i : ℝ)
                                (id
                                  (Transcendence.Shared.GenericPoint.Internal.here
                                    (Transcendence.Arith.Scl.Asym.natTop false _p1 (nat_lit 3) ℕ atTop (fun (x : ℕ) ↦ x)
                                      (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                    i genericMarker.1.2.1.1.1.1))))))))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 19815838360430182399)
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    (Transcendence.Arith.Scl.RealTerm.add
                      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                      (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                    (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ)))
                    (Transcendence.Arith.Scl.Pack.addM
                      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                      (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p23)
                      (Transcendence.Arith.Scl.Pack.atomM _p34))
                    (Transcendence.Arith.Scl.Pack.atomP _p19)
                    ((Transcendence.Arith.Scl.Rules.mul_rules false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                              (↑i : ℝ)).2.2.2.2.2.2.2.2.2.2.1
                      ((Transcendence.Arith.Scl.Rules.mul_rules false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                            (↑i : ℝ)).1
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                          (Transcendence.Arith.Scl.Pack.atomM _p48) (nat_lit 99)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 68)
                              (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p47))
                                (Transcendence.Arith.Scl.Pack.atomP _p49)
                                (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  Transcendence.Arith.Scl.Rules.one_rule)))
                            (Transcendence.Arith.Scl.Pack.ofLT
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                (Transcendence.Arith.Scl.Pack.atomM _p49))
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                (Transcendence.Arith.Scl.Pack.atomP _p48))
                              Transcendence.Arith.Scl.Rules.log_two_false.1))
                          (Eq.refl true))
                        (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero _p1 (↑i : ℝ)
                          (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero _p1
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero _p1
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p42))
                              (Transcendence.Arith.Scl.Pack.atomM _p43) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p42))
                                    (Transcendence.Arith.Scl.Pack.atomP _p44) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofLE
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)) _p1
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048576)
                                    (Transcendence.Arith.Scl.Pack.atomM _p44))
                                  (Transcendence.Arith.Scl.Pack.atomP _p43)
                                  (Transcendence.Arith.Scl.Asym.costSpecs _p1 (nat_lit 1048576) (1 : ℝ)
                                      (Transcendence.Arith.Scl.Asym.envelopeLeft _p1
                                        (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ)) _p0
                                        (Transcendence.Arith.Scl.RealTerm.reflex _p1))).1))
                              (Eq.refl true)))
                          (Transcendence.Arith.Scl.Asym.wideHead false _p1 (nat_lit 3) (↑i : ℝ)
                            (id
                              (Transcendence.Shared.GenericPoint.Internal.here
                                (Transcendence.Arith.Scl.Asym.natTop false _p1 (nat_lit 3) ℕ atTop (fun (x : ℕ) ↦ x)
                                  (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                i genericMarker.1.2.1.1.1.1))))))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 302365697638399)
                  (Transcendence.Arith.Scl.Pack.ofLT
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                      (Transcendence.Arith.Scl.Rules.L false
                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ))))
                    (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)))
                    (Transcendence.Arith.Scl.Pack.scaleM
                      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ)))
                      (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p19))
                    (Transcendence.Arith.Scl.Pack.addP _p50
                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p40))
                    ((Transcendence.Arith.Scl.Rules.log_rules false
                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ))).2.1
                      ((Transcendence.Arith.Scl.Rules.mul_rules false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                    (↑i : ℝ)).2.2.2.2.1
                        (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                            (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                            (Transcendence.Arith.Scl.Pack.atomM _p48) (nat_lit 99)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 68)
                                (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p47))
                                  (Transcendence.Arith.Scl.Pack.atomP _p49)
                                  (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    Transcendence.Arith.Scl.Rules.one_rule)))
                              (Transcendence.Arith.Scl.Pack.ofLT
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                  (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                  (Transcendence.Arith.Scl.Pack.atomM _p49))
                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                  (Transcendence.Arith.Scl.Pack.atomP _p48))
                                Transcendence.Arith.Scl.Rules.log_two_false.1))
                            (Eq.refl true)))
                        (Transcendence.Arith.Scl.Rules.nat_rules i).1)))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 19815838360430182399)
                  (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                    (Transcendence.Arith.Scl.RealTerm.add
                      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                    (Transcendence.Arith.Scl.Pack.atomM _p38)
                    (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p23)
                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1) (Transcendence.Arith.Scl.Pack.atomP _p37)))
                    (Transcendence.Arith.Scl.Rules.compareLt false false false (nat_lit 0) (nat_lit 1) (1 : ℝ)
                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) Transcendence.Arith.Scl.Rules.one_rule
                      (Transcendence.Arith.Scl.Pack.concludeLT (1 : ℝ)
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                        _p55
                        (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 2)
                          (Transcendence.Arith.Scl.Pack.atomM _p53))
                        (nat_lit 99)
                        (Transcendence.Arith.Scl.Pack.sum
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                            (Transcendence.Arith.Scl.Pack.ofLT
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                (Transcendence.Arith.Scl.Pack.atomM _p54))
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                (Transcendence.Arith.Scl.Pack.atomP _p53))
                              Transcendence.Arith.Scl.Rules.log_two_false.1))
                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 37)
                            (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                              (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p52)) _p55
                              Transcendence.Arith.Scl.Rules.one_rule)))
                        (Eq.refl true)))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1298650782789152433764674)
                    (Transcendence.Arith.Scl.Pack.ofLT
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (1 : ℝ))
                      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 18446744073709551616)
                        (Transcendence.Arith.Scl.Pack.atomM _p39))
                      _p45
                      (Transcendence.Arith.Scl.RealTerm.notLe
                        (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (1 : ℝ))
                        (Transcendence.Arith.Scl.revLe
                          (Transcendence.Arith.Scl.RealTerm.le
                            (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (1 : ℝ)))
                          (Transcendence.Arith.Scl.Rules.L false
                            (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                          (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                          (Transcendence.Arith.Scl.Rules.compareLe false false false (nat_lit 0) (nat_lit 64)
                            (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                            (1 : ℝ)
                            (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero _p1
                              (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                              (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero _p1
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero _p1
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p42))
                                  (Transcendence.Arith.Scl.Pack.atomM _p43) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p42))
                                        (Transcendence.Arith.Scl.Pack.atomP _p44)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofLE
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)) _p1
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048576)
                                        (Transcendence.Arith.Scl.Pack.atomM _p44))
                                      (Transcendence.Arith.Scl.Pack.atomP _p43)
                                      (Transcendence.Arith.Scl.Asym.costSpecs _p1 (nat_lit 1048576) (1 : ℝ)
                                          (Transcendence.Arith.Scl.Asym.envelopeLeft _p1
                                            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ)) _p0
                                            (Transcendence.Arith.Scl.RealTerm.reflex _p1))).1))
                                  (Eq.refl true)))
                              (Transcendence.Arith.Scl.Asym.wideHead false _p1 (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                                (Transcendence.Arith.Scl.Asym.wideTail false _p1 (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                                  (Transcendence.Arith.Scl.Asym.wideTail false _p1 (nat_lit 2) (↑i : ℝ)
                                    (id
                                      (Transcendence.Shared.GenericPoint.Internal.here
                                        (Transcendence.Arith.Scl.Asym.natTop false _p1 (nat_lit 3) ℕ atTop
                                          (fun (x : ℕ) ↦ x) (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                        i genericMarker.1.2.1.1.1.1)))))))
                          (Transcendence.Arith.Scl.Pack.concludeLT
                            (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                            (Transcendence.Arith.Scl.Rules.L false
                              (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                            (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p62)
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64)
                                (Transcendence.Arith.Scl.Pack.atomP _p61)))
                            (Transcendence.Arith.Scl.Pack.atomM _p60) (nat_lit 9)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                  (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                    Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p62)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p59))
                                    (Transcendence.Arith.Scl.RealTerm.eqLe
                                      (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                      Transcendence.Arith.Scl.RealTerm.zero
                                      (Transcendence.Arith.Scl.Rules.log_one_rule false))))
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                                  (Transcendence.Arith.Scl.Pack.ofLT
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10)
                                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (1 : ℝ))
                                    (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                      (nat_lit 10) (Transcendence.Arith.Scl.Pack.atomM _p61))
                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 7) _p64)
                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10)
                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (1 : ℝ))
                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 10)
                                        (Transcendence.Arith.Scl.Pack.atomP _p67))
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 7)
                                        (Transcendence.Arith.Scl.Pack.atomM _p68))
                                      (nat_lit 9)
                                      (Transcendence.Arith.Scl.Pack.ofLT
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (1 : ℝ))
                                        (Transcendence.Arith.Scl.Pack.scaleM
                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 100)
                                          (Transcendence.Arith.Scl.Pack.atomM _p67))
                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 70)
                                          (Transcendence.Arith.Scl.Pack.atomP _p68))
                                        Transcendence.Arith.Scl.Rules.log_two_false.2)
                                      (Eq.refl true)))))
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                  (Transcendence.Arith.Scl.Pack.ofLT
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) (1 : ℝ))
                                    (Transcendence.Arith.Scl.Rules.L false
                                      (Transcendence.Arith.Scl.Rules.L false
                                        (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2097152)
                                      (Transcendence.Arith.Scl.Pack.atomM _p63))
                                    (Transcendence.Arith.Scl.Pack.atomP _p60)
                                    (Transcendence.Arith.Scl.chainWS
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) (1 : ℝ)) _p1
                                      (Transcendence.Arith.Scl.Rules.L false
                                        (Transcendence.Arith.Scl.Rules.L false
                                          (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                                      (Transcendence.Arith.Scl.Pack.concludeLE
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) (1 : ℝ)) _p1
                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2097152)
                                          (Transcendence.Arith.Scl.Pack.atomP _p74))
                                        (Transcendence.Arith.Scl.Pack.atomM _p72) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                            (Transcendence.Arith.Scl.Pack.ofLE
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                                (Transcendence.Arith.Scl.Pack.atomM _p74))
                                              (Transcendence.Arith.Scl.Pack.atomP _p73)
                                              (Transcendence.Arith.Scl.RealTerm.eqGe (2 : ℝ)
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
                                                (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false
                                                  (nat_lit 2) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))))
                                          (Transcendence.Arith.Scl.Pack.ofLE
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (2 : ℝ)) _p1
                                            (Transcendence.Arith.Scl.Pack.scaleM (2 : ℝ) (nat_lit 1048576)
                                              (Transcendence.Arith.Scl.Pack.atomM _p73))
                                            (Transcendence.Arith.Scl.Pack.atomP _p72)
                                            (Transcendence.Arith.Scl.Asym.costSpecs _p1 (nat_lit 1048576) (2 : ℝ)
                                                (Transcendence.Arith.Scl.Asym.envelopeLeft _p1
                                                  (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
                                                  (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) C)
                                                  (Transcendence.Arith.Scl.Asym.envelopeRight _p1
                                                    (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ)) _p0
                                                    (Transcendence.Arith.Scl.RealTerm.reflex _p1)))).1))
                                        (Eq.refl true))
                                      (Transcendence.Arith.Scl.Asym.wideHead false _p1 (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.L false
                                          (Transcendence.Arith.Scl.Rules.L false
                                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                                        (Transcendence.Arith.Scl.Asym.wideTail false _p1 (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.L false
                                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                                          (Transcendence.Arith.Scl.Asym.wideTail false _p1 (nat_lit 1)
                                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                                            (Transcendence.Arith.Scl.Asym.wideTail false _p1 (nat_lit 2) (↑i : ℝ)
                                              (id
                                                (Transcendence.Shared.GenericPoint.Internal.here
                                                  (Transcendence.Arith.Scl.Asym.natTop false _p1 (nat_lit 3) ℕ atTop
                                                    (fun (x : ℕ) ↦ x) (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                                  i genericMarker.1.2.1.1.1.1)))))))))
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 20971071)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p59)) _p64
                                    Transcendence.Arith.Scl.Rules.one_rule))))
                            (Eq.refl true))))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1717986918399)
                    (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (↑i : ℝ))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ)))
                      (Transcendence.Arith.Scl.Pack.scaleM (↑i : ℝ) (nat_lit 69)
                        (Transcendence.Arith.Scl.Pack.atomM _p35))
                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100) _p50)
                      (Transcendence.Arith.Scl.Project.posLt (↑i : ℝ)
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (↑i : ℝ))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ)))
                        (Transcendence.Arith.Scl.Monomial.Proof.scale (↑i : ℝ) (nat_lit 69) (1 : ℝ) (↑i : ℝ)
                          (Transcendence.Arith.Scl.Monomial.Proof.join ((↑i : ℝ) * (1 : ℝ)) (↑i : ℝ)
                            ((↑i : ℝ) * (1 : ℝ))
                            (Transcendence.Arith.Scl.Monomial.Proof.merge (↑i : ℝ) (1 : ℝ) ((↑i : ℝ) * (1 : ℝ)) (1 : ℝ)
                              ((↑i : ℝ) * (1 : ℝ)) (Transcendence.Arith.Scl.Monomial.Proof.single (↑i : ℝ))
                              (Transcendence.Arith.Scl.Monomial.Proof.rfl' (1 : ℝ))
                              (Transcendence.Arith.Scl.Monomial.Proof.right ((↑i : ℝ) * (1 : ℝ))))
                            (Transcendence.Arith.Scl.Monomial.Proof.single (↑i : ℝ))))
                        (Transcendence.Arith.Scl.Monomial.Proof.scale (↑i : ℝ) (nat_lit 100)
                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ))
                          (Transcendence.Arith.Scl.Monomial.Proof.join
                            ((↑i : ℝ) * Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ))
                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑i : ℝ) * (1 : ℝ)))
                            (Transcendence.Arith.Scl.Monomial.Proof.merge (↑i : ℝ)
                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) ((↑i : ℝ) * (1 : ℝ))
                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (1 : ℝ))
                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑i : ℝ) * (1 : ℝ)))
                              (Transcendence.Arith.Scl.Monomial.Proof.single (↑i : ℝ))
                              (Transcendence.Arith.Scl.Monomial.Proof.single
                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                              (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) ((↑i : ℝ) * (1 : ℝ)) (1 : ℝ)
                                ((↑i : ℝ) * (1 : ℝ))
                                (Transcendence.Arith.Scl.Monomial.Proof.right ((↑i : ℝ) * (1 : ℝ)))))
                            (Transcendence.Arith.Scl.Monomial.Proof.merge
                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (↑i : ℝ)
                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (1 : ℝ)) ((↑i : ℝ) * (1 : ℝ))
                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑i : ℝ) * (1 : ℝ)))
                              (Transcendence.Arith.Scl.Monomial.Proof.single
                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                              (Transcendence.Arith.Scl.Monomial.Proof.single (↑i : ℝ))
                              (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (1 : ℝ) ((↑i : ℝ) * (1 : ℝ))
                                ((↑i : ℝ) * (1 : ℝ))
                                (Transcendence.Arith.Scl.Monomial.Proof.left ((↑i : ℝ) * (1 : ℝ)))))))
                        (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero _p1 (↑i : ℝ)
                          (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero _p1
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero _p1
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p42))
                              (Transcendence.Arith.Scl.Pack.atomM _p43) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p42))
                                    (Transcendence.Arith.Scl.Pack.atomP _p44) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofLE
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)) _p1
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048576)
                                    (Transcendence.Arith.Scl.Pack.atomM _p44))
                                  (Transcendence.Arith.Scl.Pack.atomP _p43)
                                  (Transcendence.Arith.Scl.Asym.costSpecs _p1 (nat_lit 1048576) (1 : ℝ)
                                      (Transcendence.Arith.Scl.Asym.envelopeLeft _p1
                                        (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ)) _p0
                                        (Transcendence.Arith.Scl.RealTerm.reflex _p1))).1))
                              (Eq.refl true)))
                          (Transcendence.Arith.Scl.Asym.wideHead false _p1 (nat_lit 3) (↑i : ℝ)
                            (id
                              (Transcendence.Shared.GenericPoint.Internal.here
                                (Transcendence.Arith.Scl.Asym.natTop false _p1 (nat_lit 3) ℕ atTop (fun (x : ℕ) ↦ x)
                                  (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                i genericMarker.1.2.1.1.1.1))))
                        Transcendence.Arith.Scl.Rules.log_two_false.1))))))))
        (Eq.refl true))
    (And.intro
      (Classical.byContradiction fun (h : ¬Fintype.card I * ((2 : ℕ) * ((4 : ℕ) * i)) ≤ i ^ (3 : ℕ)) ↦
        let _p0 :=
          Transcendence.Arith.Scl.Asym.envelope (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
              (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card I) : ℝ)));
        let _p1 :=
          Transcendence.Arith.Scl.Asym.envelope (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ)) _p0;
        let _p2 :=
          Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ)
            (Transcendence.Arith.Scl.Pack.nilB (nat_lit 113336867647015345979392));
        let _p3 :=
          Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
            _p2;
        let _p4 :=
          Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1))
            _p3;
        let _p5 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p4;
        let _p6 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) _p5;
        let _p7 :=
          Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(i ^ (3 : ℕ)) : ℝ)) _p6;
        let _p8 :=
          Transcendence.Arith.Scl.Pack.Slots.cons
            (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card I * ((2 : ℕ) * ((4 : ℕ) * i))) : ℝ)) _p7;
        let _p9 := Transcendence.Arith.Scl.Pack.Slots.cons _p1 _p8;
        let _p10 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)) _p9;
        let _p11 :=
          Transcendence.Arith.Scl.Pack.Slots.cons
            (Transcendence.Arith.Scl.Rules.L true (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ))) _p10;
        let _p12 :=
          Transcendence.Arith.Scl.Pack.Slots.cons
            (Transcendence.Arith.Scl.Rules.L true
              (Transcendence.Arith.Scl.Rules.L true (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ))))
            _p11;
        let _p13 :=
          Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑i : ℝ) ^ (3 : ℕ))) _p12;
        let _p14 :=
          Transcendence.Arith.Scl.Pack.Slots.cons
            (Transcendence.Arith.Scl.Rules.L true ((↑(Fintype.card I) : ℝ) * (↑((2 : ℕ) * ((4 : ℕ) * i)) : ℝ))) _p13;
        let _p15 :=
          Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card I) : ℝ)) _p14;
        let _p16 :=
          Transcendence.Arith.Scl.Pack.Slots.cons
            (Transcendence.Arith.Scl.Rules.L true (↑((2 : ℕ) * ((4 : ℕ) * i)) : ℝ)) _p15;
        let _p17 :=
          Transcendence.Arith.Scl.Pack.Slots.cons
            (Transcendence.Arith.Scl.Rules.L true ((↑(2 : ℕ) : ℝ) * (↑((4 : ℕ) * i) : ℝ))) _p16;
        let _p18 :=
          Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * i) : ℝ)) _p17;
        let _p19 :=
          Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑i : ℝ)))
            _p18;
        let _p20 := Transcendence.Arith.Scl.Pack.full _p19;
        let _p21 := Transcendence.Arith.Scl.Pack.tail _p20;
        let _p22 := Transcendence.Arith.Scl.Pack.tail _p21;
        let _p23 := Transcendence.Arith.Scl.Pack.tail _p22;
        let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
        let _p25 := Transcendence.Arith.Scl.Pack.tail _p24;
        let _p26 := Transcendence.Arith.Scl.Pack.tail _p25;
        let _p27 := Transcendence.Arith.Scl.Pack.tail _p26;
        let _p28 := Transcendence.Arith.Scl.Pack.tail _p27;
        let _p29 := Transcendence.Arith.Scl.Pack.tail _p28;
        let _p30 := Transcendence.Arith.Scl.Pack.tail _p29;
        let _p31 := Transcendence.Arith.Scl.Pack.atomP _p30;
        let _p32 := Transcendence.Arith.Scl.Pack.tail _p30;
        let _p33 := Transcendence.Arith.Scl.Pack.tail _p32;
        let _p34 := Transcendence.Arith.Scl.Pack.tail _p33;
        let _p35 := Transcendence.Arith.Scl.Pack.tail _p34;
        let _p36 := Transcendence.Arith.Scl.Pack.tail _p35;
        let _p37 := Transcendence.Arith.Scl.Pack.tail _p36;
        let _p38 := Transcendence.Arith.Scl.Pack.tail _p37;
        let _p39 := Transcendence.Arith.Scl.Pack.atomP _p38;
        let _p40 := Transcendence.Arith.Scl.Pack.atomP _p37;
        let _p41 := Transcendence.Arith.Scl.Pack.atomP _p29;
        let _p42 :=
          Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4194308));
        let _p43 := Transcendence.Arith.Scl.Pack.Slots.cons _p1 _p42;
        let _p44 := Transcendence.Arith.Scl.Pack.full _p43;
        let _p45 := Transcendence.Arith.Scl.Pack.tail _p44;
        let _p46 :=
          Transcendence.Arith.Scl.Pack.Slots.cons ((↑(Fintype.card I) : ℝ) * ((↑(2 : ℕ) : ℝ) * (↑((4 : ℕ) * i) : ℝ)))
            (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12));
        let _p47 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑(Fintype.card I) : ℝ) * (↑((4 : ℕ) * i) : ℝ)) _p46;
        let _p48 := Transcendence.Arith.Scl.Pack.full _p47;
        let _p49 := Transcendence.Arith.Scl.Pack.tail _p48;
        Transcendence.Arith.Scl.Pack.finish
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.ofLE
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576)
                      (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card I) : ℝ)))
                    _p1
                    (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card I) : ℝ))
                      (nat_lit 1048576) (Transcendence.Arith.Scl.Pack.atomM _p24))
                    _p31
                    (Transcendence.Arith.Scl.Asym.costSpecs _p1 (nat_lit 1048576)
                        (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card I) : ℝ))
                        (Transcendence.Arith.Scl.Asym.envelopeRight _p1
                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                            (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card I) : ℝ)))
                          (Transcendence.Arith.Scl.Asym.envelopeRight _p1
                            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ)) _p0
                            (Transcendence.Arith.Scl.RealTerm.reflex _p1)))).1)
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 18889321814091476500479)
                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p19)) _p39
                      Transcendence.Arith.Scl.Rules.one_rule)))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 9007199254740991)
                    (Transcendence.Arith.Scl.Pack.ofLT _p1
                      (Transcendence.Arith.Scl.Rules.L true
                        (Transcendence.Arith.Scl.Rules.L true (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ))))
                      (Transcendence.Arith.Scl.Pack.atomM _p30) (Transcendence.Arith.Scl.Pack.atomP _p27)
                      (Transcendence.Arith.Scl.Asym.wideHead true _p1 (nat_lit 0)
                        (Transcendence.Arith.Scl.Rules.L true
                          (Transcendence.Arith.Scl.Rules.L true (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ))))
                        (Transcendence.Arith.Scl.Asym.wideTail true _p1 (nat_lit 0)
                          (Transcendence.Arith.Scl.Rules.L true (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)))
                          (Transcendence.Arith.Scl.Asym.wideTail true _p1 (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ))
                            (Transcendence.Arith.Scl.Asym.wideTail true _p1 (nat_lit 2) (↑i : ℝ)
                              (id
                                (Transcendence.Shared.GenericPoint.Internal.here
                                  (Transcendence.Arith.Scl.Asym.natTop true _p1 (nat_lit 3) ℕ atTop (fun (x : ℕ) ↦ x)
                                    (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                  i genericMarker.1.2.1.1.1.2))))))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 9444732965739289378815)
                    (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
                      (2 : ℝ)
                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                        (Transcendence.Arith.Scl.Pack.atomM _p38))
                      (Transcendence.Arith.Scl.Pack.atomP _p35)
                      (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                        (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 3145727)
                    (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                      (Transcendence.Arith.Scl.Pack.atomM _p34) _p39
                      (Transcendence.Arith.Scl.Rules.Scale.linear (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (1 : ℝ)
                        false (nat_lit 1) (nat_lit 0) Transcendence.Arith.Scl.Rules.Scale.logTwo)))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                    (Transcendence.Arith.Scl.Pack.ofEqRev (Transcendence.Arith.Scl.Rules.L true ((↑i : ℝ) ^ (3 : ℕ)))
                      (Transcendence.Arith.Scl.Rules.L true (↑(i ^ (3 : ℕ)) : ℝ))
                      (Transcendence.Arith.Scl.Pack.atomM _p26) (Transcendence.Arith.Scl.Pack.atomP _p33)
                      (Transcendence.Arith.Scl.Rules.compareEq true (↑(i ^ (3 : ℕ)) : ℝ) ((↑i : ℝ) ^ (3 : ℕ))
                        (Transcendence.Arith.Scl.Rules.nat_pow i (3 : ℕ))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card I * ((2 : ℕ) * ((4 : ℕ) * i))) : ℝ))
                      (Transcendence.Arith.Scl.Rules.L true
                        ((↑(Fintype.card I) : ℝ) * (↑((2 : ℕ) * ((4 : ℕ) * i)) : ℝ)))
                      (Transcendence.Arith.Scl.Pack.atomM _p32) (Transcendence.Arith.Scl.Pack.atomP _p25)
                      (Transcendence.Arith.Scl.Rules.compareEq true (↑(Fintype.card I * ((2 : ℕ) * ((4 : ℕ) * i))) : ℝ)
                        ((↑(Fintype.card I) : ℝ) * (↑((2 : ℕ) * ((4 : ℕ) * i)) : ℝ))
                        (Transcendence.Arith.Scl.Rules.nat_mul (Fintype.card I) ((2 : ℕ) * ((4 : ℕ) * i))))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                      (Transcendence.Arith.Scl.Pack.ofEqRev
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                          (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)))
                        (Transcendence.Arith.Scl.Rules.L true ((↑i : ℝ) ^ (3 : ℕ)))
                        (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)) (nat_lit 3)
                          (Transcendence.Arith.Scl.Pack.atomM _p29))
                        (Transcendence.Arith.Scl.Pack.atomP _p26)
                        (Transcendence.Arith.Scl.Rules.npowLit true (↑i : ℝ) (3 : ℕ) (Eq.refl true)).2.2.1))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                      (Transcendence.Arith.Scl.Pack.ofEq
                        (Transcendence.Arith.Scl.Rules.L true (↑((2 : ℕ) * ((4 : ℕ) * i)) : ℝ))
                        (Transcendence.Arith.Scl.Rules.L true ((↑(2 : ℕ) : ℝ) * (↑((4 : ℕ) * i) : ℝ)))
                        (Transcendence.Arith.Scl.Pack.atomM _p23) (Transcendence.Arith.Scl.Pack.atomP _p22)
                        (Transcendence.Arith.Scl.Rules.compareEq true (↑((2 : ℕ) * ((4 : ℕ) * i)) : ℝ)
                          ((↑(2 : ℕ) : ℝ) * (↑((4 : ℕ) * i) : ℝ))
                          (Transcendence.Arith.Scl.Rules.nat_mul (2 : ℕ) ((4 : ℕ) * i)))))))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                    (Transcendence.Arith.Scl.Pack.ofEq (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * i) : ℝ))
                      (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑i : ℝ)))
                      (Transcendence.Arith.Scl.Pack.atomM _p21) (Transcendence.Arith.Scl.Pack.atomP _p20)
                      (Transcendence.Arith.Scl.Rules.compareEq true (↑((4 : ℕ) * i) : ℝ) ((↑(4 : ℕ) : ℝ) * (↑i : ℝ))
                        (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) i))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 3145727)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1))
                      (Transcendence.Arith.Scl.Rules.L true (2 : ℝ)) (Transcendence.Arith.Scl.Pack.atomM _p37)
                      (Transcendence.Arith.Scl.Pack.atomP _p34) (Transcendence.Arith.Scl.Rules.Scale.K2 true))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.atomM _p36) (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2) _p40)
                      (Transcendence.Arith.Scl.Rules.Scale.Kpower true (nat_lit 4) (nat_lit 2) (nat_lit 2)
                        (Eq.refl true))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 9007199254740990)
                      (Transcendence.Arith.Scl.Pack.ofLE
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (2 : ℝ)) _p1
                        (Transcendence.Arith.Scl.Pack.scaleM (2 : ℝ) (nat_lit 1048576)
                          (Transcendence.Arith.Scl.Pack.atomM _p35))
                        _p31
                        (Transcendence.Arith.Scl.Asym.costSpecs _p1 (nat_lit 1048576) (2 : ℝ)
                            (Transcendence.Arith.Scl.Asym.envelopeLeft _p1
                              (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
                              (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                                (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card I) : ℝ)))
                              (Transcendence.Arith.Scl.Asym.envelopeRight _p1
                                (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ)) _p0
                                (Transcendence.Arith.Scl.RealTerm.reflex _p1)))).1))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 2097151)
                      (Transcendence.Arith.Scl.Pack.ofLT
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                          (Transcendence.Arith.Scl.Rules.L true (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ))))
                        (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)))
                        (Transcendence.Arith.Scl.Pack.scaleM
                          (Transcendence.Arith.Scl.Rules.L true (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)))
                          (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p28))
                        (Transcendence.Arith.Scl.Pack.addP _p41
                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p39))
                        ((Transcendence.Arith.Scl.Rules.log_rules true
                                (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ))).2.1
                          (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                            (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ))
                            (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero _p1
                              (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ))
                              (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero _p1
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero _p1
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p43))
                                  (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p43))
                                        (Transcendence.Arith.Scl.Pack.atomP _p45)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofLE
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)) _p1
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048576)
                                        (Transcendence.Arith.Scl.Pack.atomM _p45))
                                      (Transcendence.Arith.Scl.Pack.atomP _p44)
                                      (Transcendence.Arith.Scl.Asym.costSpecs _p1 (nat_lit 1048576) (1 : ℝ)
                                          (Transcendence.Arith.Scl.Asym.envelopeLeft _p1
                                            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ)) _p0
                                            (Transcendence.Arith.Scl.RealTerm.reflex _p1))).1))
                                  (Eq.refl true)))
                              (Transcendence.Arith.Scl.Asym.wideHead true _p1 (nat_lit 2)
                                (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ))
                                (Transcendence.Arith.Scl.Asym.wideTail true _p1 (nat_lit 2) (↑i : ℝ)
                                  (id
                                    (Transcendence.Shared.GenericPoint.Internal.here
                                      (Transcendence.Arith.Scl.Asym.natTop true _p1 (nat_lit 3) ℕ atTop
                                        (fun (x : ℕ) ↦ x) (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                      i genericMarker.1.2.1.1.1.2))))))))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 137438953471)
                    (Transcendence.Arith.Scl.Pack.ofLT
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                        (Transcendence.Arith.Scl.Rules.L true
                          (Transcendence.Arith.Scl.Rules.L true (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)))))
                      (Transcendence.Arith.Scl.RealTerm.add
                        (Transcendence.Arith.Scl.Rules.L true (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)))
                      (Transcendence.Arith.Scl.Pack.scaleM
                        (Transcendence.Arith.Scl.Rules.L true
                          (Transcendence.Arith.Scl.Rules.L true (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ))))
                        (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p27))
                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p28)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p39))
                      ((Transcendence.Arith.Scl.Rules.log_rules true
                              (Transcendence.Arith.Scl.Rules.L true
                                (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)))).2.1
                        (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.Rules.L true (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)))
                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero _p1
                            (Transcendence.Arith.Scl.Rules.L true (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)))
                            (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero _p1
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero _p1
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p43))
                                (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p43))
                                      (Transcendence.Arith.Scl.Pack.atomP _p45) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofLE
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)) _p1
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048576)
                                      (Transcendence.Arith.Scl.Pack.atomM _p45))
                                    (Transcendence.Arith.Scl.Pack.atomP _p44)
                                    (Transcendence.Arith.Scl.Asym.costSpecs _p1 (nat_lit 1048576) (1 : ℝ)
                                        (Transcendence.Arith.Scl.Asym.envelopeLeft _p1
                                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ)) _p0
                                          (Transcendence.Arith.Scl.RealTerm.reflex _p1))).1))
                                (Eq.refl true)))
                            (Transcendence.Arith.Scl.Asym.wideHead true _p1 (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.L true (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ)))
                              (Transcendence.Arith.Scl.Asym.wideTail true _p1 (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ))
                                (Transcendence.Arith.Scl.Asym.wideTail true _p1 (nat_lit 2) (↑i : ℝ)
                                  (id
                                    (Transcendence.Shared.GenericPoint.Internal.here
                                      (Transcendence.Arith.Scl.Asym.natTop true _p1 (nat_lit 3) ℕ atTop
                                        (fun (x : ℕ) ↦ x) (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                      i genericMarker.1.2.1.1.1.2))))))))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true
                        ((↑(Fintype.card I) : ℝ) * (↑((2 : ℕ) * ((4 : ℕ) * i)) : ℝ)))
                      (Transcendence.Arith.Scl.RealTerm.add
                        (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card I) : ℝ))
                        (Transcendence.Arith.Scl.Rules.L true (↑((2 : ℕ) * ((4 : ℕ) * i)) : ℝ)))
                      (Transcendence.Arith.Scl.Pack.atomM _p25)
                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p24)
                        (Transcendence.Arith.Scl.Pack.atomP _p23))
                      ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Fintype.card I) : ℝ)
                                                (↑((2 : ℕ) * ((4 : ℕ) * i)) : ℝ)).2.2.2.2.2.2.2.2.2.2.1
                        (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                          (↑(Fintype.card I * ((2 : ℕ) * ((4 : ℕ) * i))) : ℝ)
                          ((↑(Fintype.card I) : ℝ) * (↑((2 : ℕ) * ((4 : ℕ) * i)) : ℝ))
                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero (↑(i ^ (3 : ℕ)) : ℝ)
                            (↑(Fintype.card I * ((2 : ℕ) * ((4 : ℕ) * i))) : ℝ)
                            (Transcendence.Arith.Scl.Rules.nat_rules (i ^ (3 : ℕ))).1
                            (Transcendence.Arith.Scl.Asym.natNLe (Fintype.card I * ((2 : ℕ) * ((4 : ℕ) * i)))
                                (i ^ (3 : ℕ)) h).1)
                          (Transcendence.Arith.Scl.RealTerm.eqLe (↑(Fintype.card I * ((2 : ℕ) * ((4 : ℕ) * i))) : ℝ)
                            ((↑(Fintype.card I) : ℝ) * (↑((2 : ℕ) * ((4 : ℕ) * i)) : ℝ))
                            (Transcendence.Arith.Scl.Rules.nat_mul (Fintype.card I) ((2 : ℕ) * ((4 : ℕ) * i)))))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                    (Transcendence.Arith.Scl.Pack.ofEq
                      (Transcendence.Arith.Scl.Rules.L true ((↑(4 : ℕ) : ℝ) * (↑i : ℝ)))
                      (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L true (↑i : ℝ))
                        (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 4) (nat_lit 1)))
                      (Transcendence.Arith.Scl.Pack.atomM _p20)
                      (Transcendence.Arith.Scl.Pack.addP _p41 (Transcendence.Arith.Scl.Pack.atomP _p36))
                      ((Transcendence.Arith.Scl.Rules.Scale.lift true ((↑(4 : ℕ) : ℝ) * (↑i : ℝ)) (↑i : ℝ) false
                            (nat_lit 4) (nat_lit 1)
                            (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑i : ℝ) false (nat_lit 4)
                              (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ)))
                            (Eq.refl true)).1
                        (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero _p1 (↑i : ℝ)
                          (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero _p1
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero _p1
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p43))
                              (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p43))
                                    (Transcendence.Arith.Scl.Pack.atomP _p45) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofLE
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)) _p1
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048576)
                                    (Transcendence.Arith.Scl.Pack.atomM _p45))
                                  (Transcendence.Arith.Scl.Pack.atomP _p44)
                                  (Transcendence.Arith.Scl.Asym.costSpecs _p1 (nat_lit 1048576) (1 : ℝ)
                                      (Transcendence.Arith.Scl.Asym.envelopeLeft _p1
                                        (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ)) _p0
                                        (Transcendence.Arith.Scl.RealTerm.reflex _p1))).1))
                              (Eq.refl true)))
                          (Transcendence.Arith.Scl.Asym.wideHead true _p1 (nat_lit 3) (↑i : ℝ)
                            (id
                              (Transcendence.Shared.GenericPoint.Internal.here
                                (Transcendence.Arith.Scl.Asym.natTop true _p1 (nat_lit 3) ℕ atTop (fun (x : ℕ) ↦ x)
                                  (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                i genericMarker.1.2.1.1.1.2)))))))
                  (Transcendence.Arith.Scl.Pack.sum
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                      (Transcendence.Arith.Scl.Pack.ofEq
                        (Transcendence.Arith.Scl.Rules.L true ((↑(2 : ℕ) : ℝ) * (↑((4 : ℕ) * i) : ℝ)))
                        (Transcendence.Arith.Scl.RealTerm.add
                          (Transcendence.Arith.Scl.Rules.L true (↑((4 : ℕ) * i) : ℝ))
                          (Transcendence.Arith.Scl.Rules.Scale.K true (nat_lit 2) (nat_lit 1)))
                        (Transcendence.Arith.Scl.Pack.atomM _p22)
                        (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p21) _p40)
                        ((Transcendence.Arith.Scl.Rules.Scale.lift true ((↑(2 : ℕ) : ℝ) * (↑((4 : ℕ) * i) : ℝ))
                              (↑((4 : ℕ) * i) : ℝ) false (nat_lit 2) (nat_lit 1)
                              (Transcendence.Arith.Scl.Rules.Scale.left (↑(2 : ℕ) : ℝ) (↑((4 : ℕ) * i) : ℝ) false
                                (nat_lit 2) (nat_lit 1) (Transcendence.Arith.Scl.Rules.Scale.nat (2 : ℕ)))
                              (Eq.refl true)).1
                          (Transcendence.Arith.Scl.RealTerm.notLe (↑((4 : ℕ) * i) : ℝ)
                            Transcendence.Arith.Scl.RealTerm.zero
                            (Transcendence.Arith.Scl.revLe
                              (Transcendence.Arith.Scl.RealTerm.le (↑((4 : ℕ) * i) : ℝ)
                                Transcendence.Arith.Scl.RealTerm.zero)
                              ((↑(Fintype.card I) : ℝ) * (↑((4 : ℕ) * i) : ℝ)) Transcendence.Arith.Scl.RealTerm.zero
                              ((Transcendence.Arith.Scl.Rules.mul_rules true (↑(Fintype.card I) : ℝ)
                                              (↑((4 : ℕ) * i) : ℝ)).2.2.2.2.2.1
                                (Transcendence.Arith.Scl.Rules.nat_rules (Fintype.card I)).1)
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                ((↑(Fintype.card I) : ℝ) * (↑((4 : ℕ) * i) : ℝ))
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p47))
                                (Transcendence.Arith.Scl.Pack.atomM _p48) (nat_lit 1)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                    ((↑(Fintype.card I) : ℝ) * ((↑(2 : ℕ) : ℝ) * (↑((4 : ℕ) * i) : ℝ)))
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p47))
                                    (Transcendence.Arith.Scl.Pack.atomP _p49)
                                    (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                      ((↑(Fintype.card I) : ℝ) * (↑((2 : ℕ) * ((4 : ℕ) * i)) : ℝ))
                                      ((↑(Fintype.card I) : ℝ) * ((↑(2 : ℕ) : ℝ) * (↑((4 : ℕ) * i) : ℝ)))
                                      (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero
                                        (↑(Fintype.card I * ((2 : ℕ) * ((4 : ℕ) * i))) : ℝ)
                                        ((↑(Fintype.card I) : ℝ) * (↑((2 : ℕ) * ((4 : ℕ) * i)) : ℝ))
                                        (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero
                                          (↑(i ^ (3 : ℕ)) : ℝ) (↑(Fintype.card I * ((2 : ℕ) * ((4 : ℕ) * i))) : ℝ)
                                          (Transcendence.Arith.Scl.Rules.nat_rules (i ^ (3 : ℕ))).1
                                          (Transcendence.Arith.Scl.Asym.natNLe
                                              (Fintype.card I * ((2 : ℕ) * ((4 : ℕ) * i))) (i ^ (3 : ℕ)) h).1)
                                        (Transcendence.Arith.Scl.RealTerm.eqLe
                                          (↑(Fintype.card I * ((2 : ℕ) * ((4 : ℕ) * i))) : ℝ)
                                          ((↑(Fintype.card I) : ℝ) * (↑((2 : ℕ) * ((4 : ℕ) * i)) : ℝ))
                                          (Transcendence.Arith.Scl.Rules.nat_mul (Fintype.card I)
                                            ((2 : ℕ) * ((4 : ℕ) * i)))))
                                      (Transcendence.Arith.Scl.RealTerm.eqLe
                                        ((↑(Fintype.card I) : ℝ) * (↑((2 : ℕ) * ((4 : ℕ) * i)) : ℝ))
                                        ((↑(Fintype.card I) : ℝ) * ((↑(2 : ℕ) : ℝ) * (↑((4 : ℕ) * i) : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.dist (↑(Fintype.card I) : ℝ)
                                          (↑((2 : ℕ) * ((4 : ℕ) * i)) : ℝ) ((↑(2 : ℕ) : ℝ) * (↑((4 : ℕ) * i) : ℝ))
                                          ((↑(Fintype.card I) : ℝ) * (↑((2 : ℕ) * ((4 : ℕ) * i)) : ℝ))
                                          ((↑(Fintype.card I) : ℝ) * ((↑(2 : ℕ) : ℝ) * (↑((4 : ℕ) * i) : ℝ)))
                                          (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                            ((↑(Fintype.card I) : ℝ) * (↑((2 : ℕ) * ((4 : ℕ) * i)) : ℝ)))
                                          (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                            ((↑(Fintype.card I) : ℝ) * ((↑(2 : ℕ) : ℝ) * (↑((4 : ℕ) * i) : ℝ))))
                                          (Transcendence.Arith.Scl.Rules.nat_mul (2 : ℕ) ((4 : ℕ) * i))))))
                                  (Transcendence.Arith.Scl.Pack.ofEq
                                    ((↑(Fintype.card I) : ℝ) * ((↑(2 : ℕ) : ℝ) * (↑((4 : ℕ) * i) : ℝ)))
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                      ((↑(Fintype.card I) : ℝ) * (↑((4 : ℕ) * i) : ℝ)))
                                    (Transcendence.Arith.Scl.Pack.atomM _p49)
                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2)
                                      (Transcendence.Arith.Scl.Pack.atomP _p48))
                                    (Transcendence.Arith.Scl.Monomial.Proof.dist (↑(Fintype.card I) : ℝ)
                                      ((↑(2 : ℕ) : ℝ) * (↑((4 : ℕ) * i) : ℝ))
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (↑((4 : ℕ) * i) : ℝ))
                                      ((↑(Fintype.card I) : ℝ) * ((↑(2 : ℕ) : ℝ) * (↑((4 : ℕ) * i) : ℝ)))
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                        ((↑(Fintype.card I) : ℝ) * (↑((4 : ℕ) * i) : ℝ)))
                                      (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                        ((↑(Fintype.card I) : ℝ) * ((↑(2 : ℕ) : ℝ) * (↑((4 : ℕ) * i) : ℝ))))
                                      (Transcendence.Arith.Scl.Monomial.Proof.scale (↑(Fintype.card I) : ℝ) (nat_lit 2)
                                        (↑((4 : ℕ) * i) : ℝ) ((↑(Fintype.card I) : ℝ) * (↑((4 : ℕ) * i) : ℝ))
                                        (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                          ((↑(Fintype.card I) : ℝ) * (↑((4 : ℕ) * i) : ℝ))))
                                      (Transcendence.Arith.Scl.Rules.Scale.linear
                                        ((↑(2 : ℕ) : ℝ) * (↑((4 : ℕ) * i) : ℝ)) (↑((4 : ℕ) * i) : ℝ) false (nat_lit 2)
                                        (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.Scale.left (↑(2 : ℕ) : ℝ) (↑((4 : ℕ) * i) : ℝ)
                                          false (nat_lit 2) (nat_lit 1)
                                          (Transcendence.Arith.Scl.Rules.Scale.nat (2 : ℕ)))))))
                                (Eq.refl true)))))))
                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                      (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L true (↑(i ^ (3 : ℕ)) : ℝ))
                        (Transcendence.Arith.Scl.Rules.L true (↑(Fintype.card I * ((2 : ℕ) * ((4 : ℕ) * i))) : ℝ))
                        (Transcendence.Arith.Scl.Pack.atomM _p33) (Transcendence.Arith.Scl.Pack.atomP _p32)
                        (Transcendence.Arith.Scl.liftLt true (↑(i ^ (3 : ℕ)) : ℝ)
                          (↑(Fintype.card I * ((2 : ℕ) * ((4 : ℕ) * i))) : ℝ)
                          (Transcendence.Arith.Scl.Asym.natNLe (Fintype.card I * ((2 : ℕ) * ((4 : ℕ) * i)))
                              (i ^ (3 : ℕ)) h).1
                          (Transcendence.Arith.Scl.chainSW Transcendence.Arith.Scl.RealTerm.zero ((↑i : ℝ) ^ (3 : ℕ))
                            (↑(i ^ (3 : ℕ)) : ℝ)
                            ((Transcendence.Arith.Scl.Rules.npowLit true (↑i : ℝ) (3 : ℕ) (Eq.refl true)).2.1
                              (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero _p1 (↑i : ℝ)
                                (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero _p1
                                  (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero _p1
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p43))
                                    (Transcendence.Arith.Scl.Pack.atomM _p44) (nat_lit 0)
                                    (Transcendence.Arith.Scl.Pack.sum
                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                        (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                          (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p43))
                                          (Transcendence.Arith.Scl.Pack.atomP _p45)
                                          Transcendence.Arith.Scl.Rules.one_rule))
                                      (Transcendence.Arith.Scl.Pack.ofLE
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)) _p1
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048576)
                                          (Transcendence.Arith.Scl.Pack.atomM _p45))
                                        (Transcendence.Arith.Scl.Pack.atomP _p44)
                                        (Transcendence.Arith.Scl.Asym.costSpecs _p1 (nat_lit 1048576) (1 : ℝ)
                                            (Transcendence.Arith.Scl.Asym.envelopeLeft _p1
                                              (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ)) _p0
                                              (Transcendence.Arith.Scl.RealTerm.reflex _p1))).1))
                                    (Eq.refl true)))
                                (Transcendence.Arith.Scl.Asym.wideHead true _p1 (nat_lit 3) (↑i : ℝ)
                                  (id
                                    (Transcendence.Shared.GenericPoint.Internal.here
                                      (Transcendence.Arith.Scl.Asym.natTop true _p1 (nat_lit 3) ℕ atTop
                                        (fun (x : ℕ) ↦ x) (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                      i genericMarker.1.2.1.1.1.2)))))
                            (Transcendence.Arith.Scl.RealTerm.eqGe (↑(i ^ (3 : ℕ)) : ℝ) ((↑i : ℝ) ^ (3 : ℕ))
                              (Transcendence.Arith.Scl.Rules.nat_pow i (3 : ℕ))))))))))))
          (Eq.refl true))
      (Classical.byContradiction fun (h : ¬(2 : ℝ) ^ ((4 : ℕ) * i) ≤ rexp ((↑i : ℝ) ^ (2 : ℕ) - C)) ↦
        let _p0 :=
          Transcendence.Arith.Scl.Asym.envelope (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ))
            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ));
        let _p1 :=
          Transcendence.Arith.Scl.Asym.envelope (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) C)
            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
              (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))));
        let _p2 := Transcendence.Arith.Scl.Asym.envelope _p0 _p1;
        let _p3 :=
          Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ)
            (Transcendence.Arith.Scl.Pack.nilB (nat_lit 126764939130240978693625629900900));
        let _p4 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p3;
        let _p5 :=
          Transcendence.Arith.Scl.Pack.Slots.cons
            (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))) _p4;
        let _p6 :=
          Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((↑i : ℝ) ^ (2 : ℕ))) _p5;
        let _p7 := Transcendence.Arith.Scl.Pack.Slots.cons _p2 _p6;
        let _p8 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)) _p7;
        let _p9 :=
          Transcendence.Arith.Scl.Pack.Slots.cons
            (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))) _p8;
        let _p10 :=
          Transcendence.Arith.Scl.Pack.Slots.cons
            (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ))) _p9;
        let _p11 := Transcendence.Arith.Scl.Pack.full _p10;
        let _p12 := Transcendence.Arith.Scl.Pack.tail _p11;
        let _p13 := Transcendence.Arith.Scl.Pack.tail _p12;
        let _p14 := Transcendence.Arith.Scl.Pack.tail _p13;
        let _p15 := Transcendence.Arith.Scl.Pack.atomP _p13;
        let _p16 := Transcendence.Arith.Scl.Pack.tail _p14;
        let _p17 := Transcendence.Arith.Scl.Pack.tail _p16;
        let _p18 := Transcendence.Arith.Scl.Pack.tail _p17;
        let _p19 := Transcendence.Arith.Scl.Pack.tail _p18;
        let _p20 := Transcendence.Arith.Scl.Pack.atomP _p19;
        let _p21 :=
          Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 4194308));
        let _p22 := Transcendence.Arith.Scl.Pack.Slots.cons _p2 _p21;
        let _p23 := Transcendence.Arith.Scl.Pack.full _p22;
        let _p24 := Transcendence.Arith.Scl.Pack.tail _p23;
        let _p25 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 676));
        let _p26 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p25;
        let _p27 := Transcendence.Arith.Scl.Pack.full _p26;
        let _p28 := Transcendence.Arith.Scl.Pack.tail _p27;
        let _p29 :=
          Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 83888720));
        let _p30 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (1 : ℝ)) _p29;
        let _p31 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p30;
        let _p32 :=
          Transcendence.Arith.Scl.Pack.Slots.cons
            (Transcendence.Arith.Scl.Rules.L false
              (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
            _p31;
        let _p33 := Transcendence.Arith.Scl.Pack.full _p32;
        let _p34 := Transcendence.Arith.Scl.Pack.tail _p33;
        let _p35 := Transcendence.Arith.Scl.Pack.tail _p34;
        let _p36 := Transcendence.Arith.Scl.Pack.tail _p35;
        let _p37 := Transcendence.Arith.Scl.Pack.atomP _p36;
        let _p38 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 680));
        let _p39 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p38;
        let _p40 := Transcendence.Arith.Scl.Pack.full _p39;
        let _p41 := Transcendence.Arith.Scl.Pack.tail _p40;
        let _p42 :=
          Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 12582916));
        let _p43 := Transcendence.Arith.Scl.Pack.Slots.cons (2 : ℝ) _p42;
        let _p44 := Transcendence.Arith.Scl.Pack.Slots.cons _p2 _p43;
        let _p45 := Transcendence.Arith.Scl.Pack.full _p44;
        let _p46 := Transcendence.Arith.Scl.Pack.tail _p45;
        let _p47 := Transcendence.Arith.Scl.Pack.tail _p46;
        let _p48 :=
          Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ)
            (Transcendence.Arith.Scl.Pack.nilB (nat_lit 2177807148294006166281820982530020697702400));
        let _p49 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (1 : ℝ)) _p48;
        let _p50 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p49;
        let _p51 := Transcendence.Arith.Scl.Pack.Slots.cons _p2 _p50;
        let _p52 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)) _p51;
        let _p53 :=
          Transcendence.Arith.Scl.Pack.Slots.cons
            (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))) _p52;
        let _p54 :=
          Transcendence.Arith.Scl.Pack.Slots.cons
            (Transcendence.Arith.Scl.Rules.L false
              (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
            _p53;
        let _p55 :=
          Transcendence.Arith.Scl.Pack.Slots.cons
            (Transcendence.Arith.Scl.Rules.L false (rexp ((↑i : ℝ) ^ (2 : ℕ) - C))) _p54;
        let _p56 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑i : ℝ) ^ (2 : ℕ) - C) _p55;
        let _p57 :=
          Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false ((2 : ℝ) ^ ((4 : ℕ) * i)))
            _p56;
        let _p58 :=
          Transcendence.Arith.Scl.Pack.Slots.cons ((↑((4 : ℕ) * i) : ℝ) * Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
            _p57;
        let _p59 := Transcendence.Arith.Scl.Pack.Slots.cons ((↑i : ℝ) ^ (2 : ℕ)) _p58;
        let _p60 := Transcendence.Arith.Scl.Pack.Slots.cons C _p59;
        let _p61 :=
          Transcendence.Arith.Scl.Pack.Slots.cons
            (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))) _p60;
        let _p62 :=
          Transcendence.Arith.Scl.Pack.Slots.cons
            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑i : ℝ))) _p61;
        let _p63 :=
          Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ)) _p62;
        let _p64 :=
          Transcendence.Arith.Scl.Pack.Slots.cons
            (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ))) _p63;
        let _p65 := Transcendence.Arith.Scl.Pack.full _p64;
        let _p66 := Transcendence.Arith.Scl.Pack.tail _p65;
        let _p67 := Transcendence.Arith.Scl.Pack.tail _p66;
        let _p68 := Transcendence.Arith.Scl.Pack.tail _p67;
        let _p69 := Transcendence.Arith.Scl.Pack.tail _p68;
        let _p70 := Transcendence.Arith.Scl.Pack.tail _p69;
        let _p71 := Transcendence.Arith.Scl.Pack.tail _p70;
        let _p72 := Transcendence.Arith.Scl.Pack.tail _p71;
        let _p73 := Transcendence.Arith.Scl.Pack.tail _p72;
        let _p74 := Transcendence.Arith.Scl.Pack.tail _p73;
        let _p75 := Transcendence.Arith.Scl.Pack.tail _p74;
        let _p76 := Transcendence.Arith.Scl.Pack.tail _p75;
        let _p77 := Transcendence.Arith.Scl.Pack.tail _p76;
        let _p78 := Transcendence.Arith.Scl.Pack.tail _p77;
        let _p79 := Transcendence.Arith.Scl.Pack.tail _p78;
        let _p80 := Transcendence.Arith.Scl.Pack.tail _p79;
        let _p81 := Transcendence.Arith.Scl.Pack.tail _p80;
        let _p82 := Transcendence.Arith.Scl.Pack.atomP _p81;
        let _p83 := Transcendence.Arith.Scl.Pack.atomP _p66;
        let _p84 := Transcendence.Arith.Scl.Pack.atomP _p76;
        let _p85 := Transcendence.Arith.Scl.Pack.Slots.cons (1 : ℝ) (Transcendence.Arith.Scl.Pack.nilB (nat_lit 1352));
        let _p86 := Transcendence.Arith.Scl.Pack.Slots.cons (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) _p85;
        let _p87 := Transcendence.Arith.Scl.Pack.full _p86;
        let _p88 := Transcendence.Arith.Scl.Pack.tail _p87;
        let _p89 := Transcendence.Arith.Scl.Pack.atomP _p88;
        Transcendence.Arith.Scl.Pack.finish
          (Transcendence.Arith.Scl.Pack.sum
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
                  (Transcendence.Arith.Scl.Pack.ofLT _p2 (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                    (Transcendence.Arith.Scl.Pack.atomM _p14) _p15
                    (Transcendence.Arith.Scl.Asym.wideHead false _p2 (nat_lit 2)
                      (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                      (Transcendence.Arith.Scl.Asym.wideTail false _p2 (nat_lit 2) (↑i : ℝ)
                        (id
                          (Transcendence.Shared.GenericPoint.Internal.here
                            (Transcendence.Arith.Scl.Asym.natTop false _p2 (nat_lit 3) ℕ atTop (fun (x : ℕ) ↦ x)
                              (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                            i genericMarker.1.2.1.1.2.1))))))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 31691234782560244644200392949759)
                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p10)) _p20
                    Transcendence.Arith.Scl.Rules.one_rule)))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 786431)
                  (Transcendence.Arith.Scl.Pack.ofLT
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (1 : ℝ))
                    (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 100)
                      (Transcendence.Arith.Scl.Pack.atomM _p18))
                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 70) _p20)
                    Transcendence.Arith.Scl.Rules.log_two_false.2))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 26214399)
                  (Transcendence.Arith.Scl.Pack.ofEqRev
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                      (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                    (Transcendence.Arith.Scl.Rules.L false ((↑i : ℝ) ^ (2 : ℕ)))
                    (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)) (nat_lit 2)
                      (Transcendence.Arith.Scl.Pack.atomM _p13))
                    (Transcendence.Arith.Scl.Pack.atomP _p16)
                    (Transcendence.Arith.Scl.Rules.npowLit false (↑i : ℝ) (2 : ℕ) (Eq.refl true)).2.2.1))))
            (Transcendence.Arith.Scl.Pack.sum
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
                  (Transcendence.Arith.Scl.Pack.ofLE
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576)
                      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                    _p2
                    (Transcendence.Arith.Scl.Pack.scaleM
                      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                      (nat_lit 1048576) (Transcendence.Arith.Scl.Pack.atomM _p17))
                    (Transcendence.Arith.Scl.Pack.atomP _p14)
                    (Transcendence.Arith.Scl.Asym.costSpecs _p2 (nat_lit 1048576)
                        (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                        (Transcendence.Arith.Scl.Asym.envelopeRight _p2
                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) C)
                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                            (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                          (Transcendence.Arith.Scl.Asym.envelopeRight _p2 _p0 _p1
                            (Transcendence.Arith.Scl.RealTerm.reflex _p2)))).1))
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 26214374)
                  (Transcendence.Arith.Scl.Pack.ofLT
                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                    (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)))
                    (Transcendence.Arith.Scl.Pack.scaleM
                      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                      (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p12))
                    (Transcendence.Arith.Scl.Pack.addP _p15
                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p20))
                    ((Transcendence.Arith.Scl.Rules.log_rules false
                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))).2.1
                      (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                        (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                        (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero _p2
                          (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                          (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero _p2
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero _p2
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p22))
                              (Transcendence.Arith.Scl.Pack.atomM _p23) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p22))
                                    (Transcendence.Arith.Scl.Pack.atomP _p24) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofLE
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)) _p2
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048576)
                                    (Transcendence.Arith.Scl.Pack.atomM _p24))
                                  (Transcendence.Arith.Scl.Pack.atomP _p23)
                                  (Transcendence.Arith.Scl.Asym.costSpecs _p2 (nat_lit 1048576) (1 : ℝ)
                                      (Transcendence.Arith.Scl.Asym.envelopeLeft _p2
                                        (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ))
                                        (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
                                        (Transcendence.Arith.Scl.Asym.envelopeLeft _p2 _p0 _p1
                                          (Transcendence.Arith.Scl.RealTerm.reflex _p2)))).1))
                              (Eq.refl true)))
                          (Transcendence.Arith.Scl.Asym.wideHead false _p2 (nat_lit 2)
                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                            (Transcendence.Arith.Scl.Asym.wideTail false _p2 (nat_lit 2) (↑i : ℝ)
                              (id
                                (Transcendence.Shared.GenericPoint.Internal.here
                                  (Transcendence.Arith.Scl.Asym.natTop false _p2 (nat_lit 3) ℕ atTop (fun (x : ℕ) ↦ x)
                                    (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                  i genericMarker.1.2.1.1.2.1))))))))))
              (Transcendence.Arith.Scl.Pack.sum
                (Transcendence.Arith.Scl.Pack.mul (nat_lit 26214399)
                  (Transcendence.Arith.Scl.Pack.ofEq
                    (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ)))
                    (Transcendence.Arith.Scl.RealTerm.add
                      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                      (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                    (Transcendence.Arith.Scl.Pack.atomM _p11)
                    (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p17) _p15)
                    ((Transcendence.Arith.Scl.Rules.mul_rules false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                              (↑i : ℝ)).2.2.2.2.2.2.2.2.2.2.1
                      ((Transcendence.Arith.Scl.Rules.mul_rules false (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                            (↑i : ℝ)).1
                        (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                          (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p26))
                          (Transcendence.Arith.Scl.Pack.atomM _p27) (nat_lit 99)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 68)
                              (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p26))
                                (Transcendence.Arith.Scl.Pack.atomP _p28)
                                (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                  Transcendence.Arith.Scl.Rules.one_rule)))
                            (Transcendence.Arith.Scl.Pack.ofLT
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                (Transcendence.Arith.Scl.Pack.atomM _p28))
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                (Transcendence.Arith.Scl.Pack.atomP _p27))
                              Transcendence.Arith.Scl.Rules.log_two_false.1))
                          (Eq.refl true))
                        (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero _p2 (↑i : ℝ)
                          (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero _p2
                            (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero _p2
                              (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p22))
                              (Transcendence.Arith.Scl.Pack.atomM _p23) (nat_lit 0)
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p22))
                                    (Transcendence.Arith.Scl.Pack.atomP _p24) Transcendence.Arith.Scl.Rules.one_rule))
                                (Transcendence.Arith.Scl.Pack.ofLE
                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)) _p2
                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048576)
                                    (Transcendence.Arith.Scl.Pack.atomM _p24))
                                  (Transcendence.Arith.Scl.Pack.atomP _p23)
                                  (Transcendence.Arith.Scl.Asym.costSpecs _p2 (nat_lit 1048576) (1 : ℝ)
                                      (Transcendence.Arith.Scl.Asym.envelopeLeft _p2
                                        (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ))
                                        (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
                                        (Transcendence.Arith.Scl.Asym.envelopeLeft _p2 _p0 _p1
                                          (Transcendence.Arith.Scl.RealTerm.reflex _p2)))).1))
                              (Eq.refl true)))
                          (Transcendence.Arith.Scl.Asym.wideHead false _p2 (nat_lit 3) (↑i : ℝ)
                            (id
                              (Transcendence.Shared.GenericPoint.Internal.here
                                (Transcendence.Arith.Scl.Asym.natTop false _p2 (nat_lit 3) ℕ atTop (fun (x : ℕ) ↦ x)
                                  (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                i genericMarker.1.2.1.1.2.1))))))))
                (Transcendence.Arith.Scl.Pack.sum
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1717985279999)
                    (Transcendence.Arith.Scl.Pack.ofLT
                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (1 : ℝ))
                      (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 18446744073709551616)
                        (Transcendence.Arith.Scl.Pack.atomM _p19))
                      (Transcendence.Arith.Scl.Pack.atomP _p12)
                      (Transcendence.Arith.Scl.RealTerm.notLe
                        (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (1 : ℝ))
                        (Transcendence.Arith.Scl.revLe
                          (Transcendence.Arith.Scl.RealTerm.le
                            (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (1 : ℝ)))
                          (Transcendence.Arith.Scl.Rules.L false
                            (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                          (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                          (Transcendence.Arith.Scl.Rules.compareLe false false false (nat_lit 0) (nat_lit 64)
                            (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                            (1 : ℝ)
                            (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero _p2
                              (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                              (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero _p2
                                (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero _p2
                                  (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p22))
                                  (Transcendence.Arith.Scl.Pack.atomM _p23) (nat_lit 0)
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                      (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                        (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p22))
                                        (Transcendence.Arith.Scl.Pack.atomP _p24)
                                        Transcendence.Arith.Scl.Rules.one_rule))
                                    (Transcendence.Arith.Scl.Pack.ofLE
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)) _p2
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048576)
                                        (Transcendence.Arith.Scl.Pack.atomM _p24))
                                      (Transcendence.Arith.Scl.Pack.atomP _p23)
                                      (Transcendence.Arith.Scl.Asym.costSpecs _p2 (nat_lit 1048576) (1 : ℝ)
                                          (Transcendence.Arith.Scl.Asym.envelopeLeft _p2
                                            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ))
                                            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
                                            (Transcendence.Arith.Scl.Asym.envelopeLeft _p2 _p0 _p1
                                              (Transcendence.Arith.Scl.RealTerm.reflex _p2)))).1))
                                  (Eq.refl true)))
                              (Transcendence.Arith.Scl.Asym.wideHead false _p2 (nat_lit 1)
                                (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                                (Transcendence.Arith.Scl.Asym.wideTail false _p2 (nat_lit 1)
                                  (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                                  (Transcendence.Arith.Scl.Asym.wideTail false _p2 (nat_lit 2) (↑i : ℝ)
                                    (id
                                      (Transcendence.Shared.GenericPoint.Internal.here
                                        (Transcendence.Arith.Scl.Asym.natTop false _p2 (nat_lit 3) ℕ atTop
                                          (fun (x : ℕ) ↦ x) (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                        i genericMarker.1.2.1.1.2.1)))))))
                          (Transcendence.Arith.Scl.Pack.concludeLT
                            (Transcendence.Arith.Scl.RealTerm.add (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                            (Transcendence.Arith.Scl.Rules.L false
                              (Transcendence.Arith.Scl.Rules.L false (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                            (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p35)
                              (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64)
                                (Transcendence.Arith.Scl.Pack.atomP _p34)))
                            (Transcendence.Arith.Scl.Pack.atomM _p33) (nat_lit 9)
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                  (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                    Transcendence.Arith.Scl.RealTerm.zero (Transcendence.Arith.Scl.Pack.atomM _p35)
                                    (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p32))
                                    (Transcendence.Arith.Scl.RealTerm.eqLe
                                      (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                      Transcendence.Arith.Scl.RealTerm.zero
                                      (Transcendence.Arith.Scl.Rules.log_one_rule false))))
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                                  (Transcendence.Arith.Scl.Pack.ofLT
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10)
                                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (1 : ℝ))
                                    (Transcendence.Arith.Scl.Pack.scaleM (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                      (nat_lit 10) (Transcendence.Arith.Scl.Pack.atomM _p34))
                                    (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 7) _p37)
                                    (Transcendence.Arith.Scl.Pack.concludeLT
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10)
                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (1 : ℝ))
                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 10)
                                        (Transcendence.Arith.Scl.Pack.atomP _p40))
                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 7)
                                        (Transcendence.Arith.Scl.Pack.atomM _p41))
                                      (nat_lit 9)
                                      (Transcendence.Arith.Scl.Pack.ofLT
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (1 : ℝ))
                                        (Transcendence.Arith.Scl.Pack.scaleM
                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 100)
                                          (Transcendence.Arith.Scl.Pack.atomM _p40))
                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 70)
                                          (Transcendence.Arith.Scl.Pack.atomP _p41))
                                        Transcendence.Arith.Scl.Rules.log_two_false.2)
                                      (Eq.refl true)))))
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                  (Transcendence.Arith.Scl.Pack.ofLT
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) (1 : ℝ))
                                    (Transcendence.Arith.Scl.Rules.L false
                                      (Transcendence.Arith.Scl.Rules.L false
                                        (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2097152)
                                      (Transcendence.Arith.Scl.Pack.atomM _p36))
                                    (Transcendence.Arith.Scl.Pack.atomP _p33)
                                    (Transcendence.Arith.Scl.chainWS
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) (1 : ℝ)) _p2
                                      (Transcendence.Arith.Scl.Rules.L false
                                        (Transcendence.Arith.Scl.Rules.L false
                                          (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                                      (Transcendence.Arith.Scl.Pack.concludeLE
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) (1 : ℝ)) _p2
                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2097152)
                                          (Transcendence.Arith.Scl.Pack.atomP _p47))
                                        (Transcendence.Arith.Scl.Pack.atomM _p45) (nat_lit 0)
                                        (Transcendence.Arith.Scl.Pack.sum
                                          (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                            (Transcendence.Arith.Scl.Pack.ofLE
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ)) (2 : ℝ)
                                              (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                                (Transcendence.Arith.Scl.Pack.atomM _p47))
                                              (Transcendence.Arith.Scl.Pack.atomP _p46)
                                              (Transcendence.Arith.Scl.RealTerm.eqGe (2 : ℝ)
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (1 : ℝ))
                                                (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ) (1 : ℝ) false
                                                  (nat_lit 2) (nat_lit 0)
                                                  (Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))))
                                          (Transcendence.Arith.Scl.Pack.ofLE
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (2 : ℝ)) _p2
                                            (Transcendence.Arith.Scl.Pack.scaleM (2 : ℝ) (nat_lit 1048576)
                                              (Transcendence.Arith.Scl.Pack.atomM _p46))
                                            (Transcendence.Arith.Scl.Pack.atomP _p45)
                                            (Transcendence.Arith.Scl.Asym.costSpecs _p2 (nat_lit 1048576) (2 : ℝ)
                                                (Transcendence.Arith.Scl.Asym.envelopeRight _p2
                                                  (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ))
                                                  (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
                                                  (Transcendence.Arith.Scl.Asym.envelopeLeft _p2 _p0 _p1
                                                    (Transcendence.Arith.Scl.RealTerm.reflex _p2)))).1))
                                        (Eq.refl true))
                                      (Transcendence.Arith.Scl.Asym.wideHead false _p2 (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.L false
                                          (Transcendence.Arith.Scl.Rules.L false
                                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                                        (Transcendence.Arith.Scl.Asym.wideTail false _p2 (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.L false
                                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                                          (Transcendence.Arith.Scl.Asym.wideTail false _p2 (nat_lit 1)
                                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                                            (Transcendence.Arith.Scl.Asym.wideTail false _p2 (nat_lit 2) (↑i : ℝ)
                                              (id
                                                (Transcendence.Shared.GenericPoint.Internal.here
                                                  (Transcendence.Arith.Scl.Asym.natTop false _p2 (nat_lit 3) ℕ atTop
                                                    (fun (x : ℕ) ↦ x) (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                                  i genericMarker.1.2.1.1.2.1)))))))))
                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 20971071)
                                  (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                    (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p32)) _p37
                                    Transcendence.Arith.Scl.Rules.one_rule))))
                            (Eq.refl true))))))
                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 26214399)
                    (Transcendence.Arith.Scl.Pack.ofLE (Transcendence.Arith.Scl.Rules.L false ((↑i : ℝ) ^ (2 : ℕ)))
                      (Transcendence.Arith.Scl.RealTerm.add
                        (Transcendence.Arith.Scl.Rules.L false
                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ)))
                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3)
                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                      (Transcendence.Arith.Scl.Pack.atomM _p16)
                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p11)
                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 3) (Transcendence.Arith.Scl.Pack.atomP _p18)))
                      (Transcendence.Arith.Scl.Rules.compareLe false false false (nat_lit 0) (nat_lit 3)
                        ((↑i : ℝ) ^ (2 : ℕ)) (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ))
                        ((Transcendence.Arith.Scl.Rules.npowLit false (↑i : ℝ) (2 : ℕ) (Eq.refl true)).2.1
                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero _p2 (↑i : ℝ)
                            (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero _p2
                              (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero _p2
                                (Transcendence.Arith.Scl.Pack.zeroP (Transcendence.Arith.Scl.Pack.envOf _p22))
                                (Transcendence.Arith.Scl.Pack.atomM _p23) (nat_lit 0)
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p22))
                                      (Transcendence.Arith.Scl.Pack.atomP _p24) Transcendence.Arith.Scl.Rules.one_rule))
                                  (Transcendence.Arith.Scl.Pack.ofLE
                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)) _p2
                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048576)
                                      (Transcendence.Arith.Scl.Pack.atomM _p24))
                                    (Transcendence.Arith.Scl.Pack.atomP _p23)
                                    (Transcendence.Arith.Scl.Asym.costSpecs _p2 (nat_lit 1048576) (1 : ℝ)
                                        (Transcendence.Arith.Scl.Asym.envelopeLeft _p2
                                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (1 : ℝ))
                                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (2 : ℝ))
                                          (Transcendence.Arith.Scl.Asym.envelopeLeft _p2 _p0 _p1
                                            (Transcendence.Arith.Scl.RealTerm.reflex _p2)))).1))
                                (Eq.refl true)))
                            (Transcendence.Arith.Scl.Asym.wideHead false _p2 (nat_lit 3) (↑i : ℝ)
                              (id
                                (Transcendence.Shared.GenericPoint.Internal.here
                                  (Transcendence.Arith.Scl.Asym.natTop false _p2 (nat_lit 3) ℕ atTop (fun (x : ℕ) ↦ x)
                                    (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                  i genericMarker.1.2.1.1.2.1)))))
                        (Transcendence.Arith.Scl.Pack.concludeLE ((↑i : ℝ) ^ (2 : ℕ))
                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8)
                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ)))
                          (Transcendence.Arith.Scl.Pack.atomP _p70)
                          (Transcendence.Arith.Scl.Pack.scaleM
                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ)) (nat_lit 8)
                            (Transcendence.Arith.Scl.Pack.atomM _p66))
                          (nat_lit 1717986918399)
                          (Transcendence.Arith.Scl.Pack.sum
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1717986918399)
                                    (Transcendence.Arith.Scl.Pack.ofLT
                                      (Transcendence.Arith.Scl.Rules.L false (rexp ((↑i : ℝ) ^ (2 : ℕ) - C)))
                                      (Transcendence.Arith.Scl.Rules.L false ((2 : ℝ) ^ ((4 : ℕ) * i)))
                                      (Transcendence.Arith.Scl.Pack.atomM _p74)
                                      (Transcendence.Arith.Scl.Pack.atomP _p72)
                                      (Transcendence.Arith.Scl.liftLt false (rexp ((↑i : ℝ) ^ (2 : ℕ) - C))
                                        ((2 : ℝ) ^ ((4 : ℕ) * i))
                                        (Transcendence.Arith.Scl.Asym.realNLe ((2 : ℝ) ^ ((4 : ℕ) * i))
                                          (rexp ((↑i : ℝ) ^ (2 : ℕ) - C)) h)
                                        (Transcendence.Arith.Scl.Rules.exp_false ((↑i : ℝ) ^ (2 : ℕ) - C)).1)))
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 544451787073501541068694033990644143226879)
                                    (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p64))
                                      _p82 Transcendence.Arith.Scl.Rules.one_rule)))
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 450359962737049599)
                                    (Transcendence.Arith.Scl.Pack.ofEqRev Transcendence.Arith.Scl.RealTerm.zero
                                      (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                      (Transcendence.Arith.Scl.Pack.zeroM (Transcendence.Arith.Scl.Pack.envOf _p64))
                                      (Transcendence.Arith.Scl.Pack.atomP _p80)
                                      (Transcendence.Arith.Scl.Rules.log_one_rule false)))
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 4503599627370495)
                                    (Transcendence.Arith.Scl.Pack.ofLT
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (1 : ℝ))
                                      (Transcendence.Arith.Scl.Pack.scaleM
                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 100)
                                        (Transcendence.Arith.Scl.Pack.atomM _p79))
                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 70) _p82)
                                      Transcendence.Arith.Scl.Rules.log_two_false.2))))
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1638399)
                                    (Transcendence.Arith.Scl.Pack.ofLT _p2
                                      (Transcendence.Arith.Scl.Rules.L false
                                        (Transcendence.Arith.Scl.Rules.L false
                                          (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                                      (Transcendence.Arith.Scl.Pack.atomM _p78)
                                      (Transcendence.Arith.Scl.Pack.atomP _p75)
                                      (Transcendence.Arith.Scl.Asym.wideHead false _p2 (nat_lit 0)
                                        (Transcendence.Arith.Scl.Rules.L false
                                          (Transcendence.Arith.Scl.Rules.L false
                                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                                        (Transcendence.Arith.Scl.Asym.wideTail false _p2 (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.L false
                                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                                          (Transcendence.Arith.Scl.Asym.wideTail false _p2 (nat_lit 1)
                                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                                            (Transcendence.Arith.Scl.Asym.wideTail false _p2 (nat_lit 2) (↑i : ℝ)
                                              (id
                                                (Transcendence.Shared.GenericPoint.Internal.here
                                                  (Transcendence.Arith.Scl.Asym.natTop false _p2 (nat_lit 3) ℕ atTop
                                                    (fun (x : ℕ) ↦ x) (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                                  i genericMarker.1.2.1.1.2.1))))))))
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1717986918399)
                                    (Transcendence.Arith.Scl.Pack.ofEqRev ((↑i : ℝ) ^ (2 : ℕ) - C)
                                      (Transcendence.Arith.Scl.Rules.L false (rexp ((↑i : ℝ) ^ (2 : ℕ) - C)))
                                      (Transcendence.Arith.Scl.Pack.atomM _p73)
                                      (Transcendence.Arith.Scl.Pack.atomP _p74)
                                      (Transcendence.Arith.Scl.Rules.exp_false ((↑i : ℝ) ^ (2 : ℕ) - C)).2)))
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1717986918399)
                                    (Transcendence.Arith.Scl.Pack.ofEq
                                      (Transcendence.Arith.Scl.Rules.L false ((2 : ℝ) ^ ((4 : ℕ) * i)))
                                      ((↑((4 : ℕ) * i) : ℝ) * Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                      (Transcendence.Arith.Scl.Pack.atomM _p72)
                                      (Transcendence.Arith.Scl.Pack.atomP _p71)
                                      (Transcendence.Arith.Scl.Rules.pow_rules false (2 : ℝ) ((4 : ℕ) * i)).2.2.1))
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1717986918399)
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.add ((↑i : ℝ) ^ (2 : ℕ))
                                        (Transcendence.Arith.Scl.RealTerm.neg C))
                                      ((↑i : ℝ) ^ (2 : ℕ) - C)
                                      (Transcendence.Arith.Scl.Pack.addM ((↑i : ℝ) ^ (2 : ℕ))
                                        (Transcendence.Arith.Scl.RealTerm.neg C)
                                        (Transcendence.Arith.Scl.Pack.atomM _p70)
                                        (Transcendence.Arith.Scl.Pack.negM C (Transcendence.Arith.Scl.Pack.atomP _p69)))
                                      (Transcendence.Arith.Scl.Pack.atomP _p73)
                                      (Transcendence.Arith.Scl.Rules.sub_rule ((↑i : ℝ) ^ (2 : ℕ)) C))))))
                            (Transcendence.Arith.Scl.Pack.sum
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1717986918399)
                                    (Transcendence.Arith.Scl.Pack.ofEq
                                      ((↑((4 : ℕ) * i) : ℝ) * Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑i : ℝ)))
                                      (Transcendence.Arith.Scl.Pack.atomM _p71)
                                      (Transcendence.Arith.Scl.Pack.atomP _p67)
                                      (Transcendence.Arith.Scl.Monomial.Proof.dist
                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (↑((4 : ℕ) * i) : ℝ)
                                        ((↑(4 : ℕ) : ℝ) * (↑i : ℝ))
                                        ((↑((4 : ℕ) * i) : ℝ) * Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑i : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.join
                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑((4 : ℕ) * i) : ℝ))
                                          ((↑((4 : ℕ) * i) : ℝ) * Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) *
                                            ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ)))
                                          (Transcendence.Arith.Scl.Monomial.Proof.merge
                                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (↑((4 : ℕ) * i) : ℝ)
                                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (1 : ℝ))
                                            ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ))
                                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) *
                                              ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ)))
                                            (Transcendence.Arith.Scl.Monomial.Proof.single
                                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                            (Transcendence.Arith.Scl.Monomial.Proof.single (↑((4 : ℕ) * i) : ℝ))
                                            (Transcendence.Arith.Scl.Monomial.Proof.takeL
                                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (1 : ℝ)
                                              ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ)) ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ))
                                              (Transcendence.Arith.Scl.Monomial.Proof.left
                                                ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ)))))
                                          (Transcendence.Arith.Scl.Monomial.Proof.merge (↑((4 : ℕ) * i) : ℝ)
                                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                            ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ))
                                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (1 : ℝ))
                                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) *
                                              ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ)))
                                            (Transcendence.Arith.Scl.Monomial.Proof.single (↑((4 : ℕ) * i) : ℝ))
                                            (Transcendence.Arith.Scl.Monomial.Proof.single
                                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                            (Transcendence.Arith.Scl.Monomial.Proof.takeR
                                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                              ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ)) (1 : ℝ) ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ))
                                              (Transcendence.Arith.Scl.Monomial.Proof.right
                                                ((↑((4 : ℕ) * i) : ℝ) * (1 : ℝ))))))
                                        (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑i : ℝ))))
                                        (Transcendence.Arith.Scl.Rules.nat_mul (4 : ℕ) i))))
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1717986918399)
                                    (Transcendence.Arith.Scl.Pack.ofEq
                                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑i : ℝ)))
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ)))
                                      (Transcendence.Arith.Scl.Pack.atomM _p67)
                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 4) _p83)
                                      (Transcendence.Arith.Scl.Monomial.Proof.dist
                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) ((↑(4 : ℕ) : ℝ) * (↑i : ℝ))
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (↑i : ℝ))
                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑i : ℝ)))
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4)
                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ)))
                                        (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * ((↑(4 : ℕ) : ℝ) * (↑i : ℝ))))
                                        (Transcendence.Arith.Scl.Monomial.Proof.scale
                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 4) (↑i : ℝ)
                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ))
                                          (Transcendence.Arith.Scl.Monomial.Proof.rfl'
                                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ))))
                                        (Transcendence.Arith.Scl.Rules.Scale.linear ((↑(4 : ℕ) : ℝ) * (↑i : ℝ)) (↑i : ℝ)
                                          false (nat_lit 4) (nat_lit 0)
                                          (Transcendence.Arith.Scl.Rules.Scale.left (↑(4 : ℕ) : ℝ) (↑i : ℝ) false
                                            (nat_lit 4) (nat_lit 1)
                                            (Transcendence.Arith.Scl.Rules.Scale.nat (4 : ℕ))))))))
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1638399)
                                    (Transcendence.Arith.Scl.Pack.ofLE
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) C) _p2
                                      (Transcendence.Arith.Scl.Pack.scaleM C (nat_lit 1048576)
                                        (Transcendence.Arith.Scl.Pack.atomM _p69))
                                      (Transcendence.Arith.Scl.Pack.atomP _p78)
                                      (Transcendence.Arith.Scl.Asym.costSpecs _p2 (nat_lit 1048576) C
                                          (Transcendence.Arith.Scl.Asym.envelopeLeft _p2
                                            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) C)
                                            (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                                              (Transcendence.Arith.Scl.Rules.L false
                                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                                            (Transcendence.Arith.Scl.Asym.envelopeRight _p2 _p0 _p1
                                              (Transcendence.Arith.Scl.RealTerm.reflex _p2)))).1))
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 450359962737049599)
                                    (Transcendence.Arith.Scl.Pack.ofLT
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                                        (Transcendence.Arith.Scl.Rules.L false
                                          (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                                      (Transcendence.Arith.Scl.RealTerm.add
                                        (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)))
                                      (Transcendence.Arith.Scl.Pack.scaleM
                                        (Transcendence.Arith.Scl.Rules.L false
                                          (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                                        (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p76))
                                      (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p77)
                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p82))
                                      ((Transcendence.Arith.Scl.Rules.log_rules false
                                              (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))).2.1
                                        (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                                          (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero _p2
                                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                                            (Transcendence.Arith.Scl.RealTerm.weaken
                                              Transcendence.Arith.Scl.RealTerm.zero _p2
                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                Transcendence.Arith.Scl.RealTerm.zero _p2
                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                  (Transcendence.Arith.Scl.Pack.envOf _p22))
                                                (Transcendence.Arith.Scl.Pack.atomM _p23) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                        (Transcendence.Arith.Scl.Pack.envOf _p22))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p24)
                                                      Transcendence.Arith.Scl.Rules.one_rule))
                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ))
                                                    _p2
                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048576)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p24))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p23)
                                                    (Transcendence.Arith.Scl.Asym.costSpecs _p2 (nat_lit 1048576)
                                                        (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Asym.envelopeLeft _p2
                                                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                                                            (1 : ℝ))
                                                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                                                            (2 : ℝ))
                                                          (Transcendence.Arith.Scl.Asym.envelopeLeft _p2 _p0 _p1
                                                            (Transcendence.Arith.Scl.RealTerm.reflex _p2)))).1))
                                                (Eq.refl true)))
                                            (Transcendence.Arith.Scl.Asym.wideHead false _p2 (nat_lit 2)
                                              (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                                              (Transcendence.Arith.Scl.Asym.wideTail false _p2 (nat_lit 2) (↑i : ℝ)
                                                (id
                                                  (Transcendence.Shared.GenericPoint.Internal.here
                                                    (Transcendence.Arith.Scl.Asym.natTop false _p2 (nat_lit 3) ℕ atTop
                                                      (fun (x : ℕ) ↦ x)
                                                      (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                                    i genericMarker.1.2.1.1.2.1)))))))))))
                              (Transcendence.Arith.Scl.Pack.sum
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 24)
                                    (Transcendence.Arith.Scl.Pack.ofLT
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                                        (Transcendence.Arith.Scl.Rules.L false
                                          (Transcendence.Arith.Scl.Rules.L false
                                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))))
                                      (Transcendence.Arith.Scl.RealTerm.add
                                        (Transcendence.Arith.Scl.Rules.L false
                                          (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)))
                                      (Transcendence.Arith.Scl.Pack.scaleM
                                        (Transcendence.Arith.Scl.Rules.L false
                                          (Transcendence.Arith.Scl.Rules.L false
                                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                                        (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p75))
                                      (Transcendence.Arith.Scl.Pack.addP _p84
                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p82))
                                      ((Transcendence.Arith.Scl.Rules.log_rules false
                                              (Transcendence.Arith.Scl.Rules.L false
                                                (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))).2.1
                                        (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                                          (Transcendence.Arith.Scl.Rules.L false
                                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero _p2
                                            (Transcendence.Arith.Scl.Rules.L false
                                              (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                                            (Transcendence.Arith.Scl.RealTerm.weaken
                                              Transcendence.Arith.Scl.RealTerm.zero _p2
                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                Transcendence.Arith.Scl.RealTerm.zero _p2
                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                  (Transcendence.Arith.Scl.Pack.envOf _p22))
                                                (Transcendence.Arith.Scl.Pack.atomM _p23) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                        (Transcendence.Arith.Scl.Pack.envOf _p22))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p24)
                                                      Transcendence.Arith.Scl.Rules.one_rule))
                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ))
                                                    _p2
                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048576)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p24))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p23)
                                                    (Transcendence.Arith.Scl.Asym.costSpecs _p2 (nat_lit 1048576)
                                                        (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Asym.envelopeLeft _p2
                                                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                                                            (1 : ℝ))
                                                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                                                            (2 : ℝ))
                                                          (Transcendence.Arith.Scl.Asym.envelopeLeft _p2 _p0 _p1
                                                            (Transcendence.Arith.Scl.RealTerm.reflex _p2)))).1))
                                                (Eq.refl true)))
                                            (Transcendence.Arith.Scl.Asym.wideHead false _p2 (nat_lit 1)
                                              (Transcendence.Arith.Scl.Rules.L false
                                                (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                                              (Transcendence.Arith.Scl.Asym.wideTail false _p2 (nat_lit 1)
                                                (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                                                (Transcendence.Arith.Scl.Asym.wideTail false _p2 (nat_lit 2) (↑i : ℝ)
                                                  (id
                                                    (Transcendence.Shared.GenericPoint.Internal.here
                                                      (Transcendence.Arith.Scl.Asym.natTop false _p2 (nat_lit 3) ℕ atTop
                                                        (fun (x : ℕ) ↦ x)
                                                        (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                                      i genericMarker.1.2.1.1.2.1))))))))))
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 450359962737049599)
                                    (Transcendence.Arith.Scl.Pack.ofEqRev
                                      (Transcendence.Arith.Scl.RealTerm.add
                                        (Transcendence.Arith.Scl.Rules.L false
                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                        (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                                      (Transcendence.Arith.Scl.Rules.L false
                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ)))
                                      (Transcendence.Arith.Scl.Pack.addM
                                        (Transcendence.Arith.Scl.Rules.L false
                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                        (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                                        (Transcendence.Arith.Scl.Pack.atomM _p68)
                                        (Transcendence.Arith.Scl.Pack.atomM _p77))
                                      (Transcendence.Arith.Scl.Pack.atomP _p65)
                                      ((Transcendence.Arith.Scl.Rules.mul_rules false
                                                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                                                (↑i : ℝ)).2.2.2.2.2.2.2.2.2.2.1
                                        ((Transcendence.Arith.Scl.Rules.mul_rules false
                                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (↑i : ℝ)).1
                                          (Transcendence.Arith.Scl.Pack.concludeLT Transcendence.Arith.Scl.RealTerm.zero
                                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                            (Transcendence.Arith.Scl.Pack.zeroP
                                              (Transcendence.Arith.Scl.Pack.envOf _p26))
                                            (Transcendence.Arith.Scl.Pack.atomM _p27) (nat_lit 99)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 68)
                                                (Transcendence.Arith.Scl.Pack.ofLE Transcendence.Arith.Scl.RealTerm.zero
                                                  (1 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p26))
                                                  (Transcendence.Arith.Scl.Pack.atomP _p28)
                                                  (Transcendence.Arith.Scl.RealTerm.weaken
                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                    Transcendence.Arith.Scl.Rules.one_rule)))
                                              (Transcendence.Arith.Scl.Pack.ofLT
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                                  (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                                  (Transcendence.Arith.Scl.Pack.atomM _p28))
                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                                  (Transcendence.Arith.Scl.Pack.atomP _p27))
                                                Transcendence.Arith.Scl.Rules.log_two_false.1))
                                            (Eq.refl true))
                                          (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero _p2
                                            (↑i : ℝ)
                                            (Transcendence.Arith.Scl.RealTerm.weaken
                                              Transcendence.Arith.Scl.RealTerm.zero _p2
                                              (Transcendence.Arith.Scl.Pack.concludeLT
                                                Transcendence.Arith.Scl.RealTerm.zero _p2
                                                (Transcendence.Arith.Scl.Pack.zeroP
                                                  (Transcendence.Arith.Scl.Pack.envOf _p22))
                                                (Transcendence.Arith.Scl.Pack.atomM _p23) (nat_lit 0)
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                        (Transcendence.Arith.Scl.Pack.envOf _p22))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p24)
                                                      Transcendence.Arith.Scl.Rules.one_rule))
                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                    (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ))
                                                    _p2
                                                    (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048576)
                                                      (Transcendence.Arith.Scl.Pack.atomM _p24))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p23)
                                                    (Transcendence.Arith.Scl.Asym.costSpecs _p2 (nat_lit 1048576)
                                                        (1 : ℝ)
                                                        (Transcendence.Arith.Scl.Asym.envelopeLeft _p2
                                                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                                                            (1 : ℝ))
                                                          (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                                                            (2 : ℝ))
                                                          (Transcendence.Arith.Scl.Asym.envelopeLeft _p2 _p0 _p1
                                                            (Transcendence.Arith.Scl.RealTerm.reflex _p2)))).1))
                                                (Eq.refl true)))
                                            (Transcendence.Arith.Scl.Asym.wideHead false _p2 (nat_lit 3) (↑i : ℝ)
                                              (id
                                                (Transcendence.Shared.GenericPoint.Internal.here
                                                  (Transcendence.Arith.Scl.Asym.natTop false _p2 (nat_lit 3) ℕ atTop
                                                    (fun (x : ℕ) ↦ x) (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                                  i genericMarker.1.2.1.1.2.1)))))))))
                                (Transcendence.Arith.Scl.Pack.sum
                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 6871947673599)
                                    (Transcendence.Arith.Scl.Pack.ofLT
                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536)
                                        (Transcendence.Arith.Scl.Rules.L false
                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ))))
                                      (Transcendence.Arith.Scl.RealTerm.add
                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ))
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (1 : ℝ)))
                                      (Transcendence.Arith.Scl.Pack.scaleM
                                        (Transcendence.Arith.Scl.Rules.L false
                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ)))
                                        (nat_lit 65536) (Transcendence.Arith.Scl.Pack.atomM _p65))
                                      (Transcendence.Arith.Scl.Pack.addP _p83
                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1048576) _p82))
                                      ((Transcendence.Arith.Scl.Rules.log_rules false
                                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ) * (↑i : ℝ))).2.1
                                        ((Transcendence.Arith.Scl.Rules.mul_rules false
                                                      (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                                      (↑i : ℝ)).2.2.2.2.1
                                          (Transcendence.Arith.Scl.RealTerm.weaken Transcendence.Arith.Scl.RealTerm.zero
                                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              Transcendence.Arith.Scl.RealTerm.zero
                                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                              (Transcendence.Arith.Scl.Pack.zeroP
                                                (Transcendence.Arith.Scl.Pack.envOf _p26))
                                              (Transcendence.Arith.Scl.Pack.atomM _p27) (nat_lit 99)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.mul (nat_lit 68)
                                                  (Transcendence.Arith.Scl.Pack.ofLE
                                                    Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                    (Transcendence.Arith.Scl.Pack.zeroM
                                                      (Transcendence.Arith.Scl.Pack.envOf _p26))
                                                    (Transcendence.Arith.Scl.Pack.atomP _p28)
                                                    (Transcendence.Arith.Scl.RealTerm.weaken
                                                      Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                      Transcendence.Arith.Scl.Rules.one_rule)))
                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                                    (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p28))
                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                                    (Transcendence.Arith.Scl.Pack.atomP _p27))
                                                  Transcendence.Arith.Scl.Rules.log_two_false.1))
                                              (Eq.refl true)))
                                          (Transcendence.Arith.Scl.Rules.nat_rules i).1))))
                                  (Transcendence.Arith.Scl.Pack.sum
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 450359962737049599)
                                      (Transcendence.Arith.Scl.Pack.ofLT (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                        (Transcendence.Arith.Scl.RealTerm.add
                                          (Transcendence.Arith.Scl.Rules.L false
                                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1)
                                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                                        (Transcendence.Arith.Scl.Pack.atomM _p80)
                                        (Transcendence.Arith.Scl.Pack.addP (Transcendence.Arith.Scl.Pack.atomP _p68)
                                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 1)
                                            (Transcendence.Arith.Scl.Pack.atomP _p79)))
                                        (Transcendence.Arith.Scl.Rules.compareLt false false false (nat_lit 0)
                                          (nat_lit 1) (1 : ℝ) (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                          Transcendence.Arith.Scl.Rules.one_rule
                                          (Transcendence.Arith.Scl.Pack.concludeLT (1 : ℝ)
                                            (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                            _p89
                                            (Transcendence.Arith.Scl.Pack.scaleM
                                              (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 2)
                                              (Transcendence.Arith.Scl.Pack.atomM _p87))
                                            (nat_lit 99)
                                            (Transcendence.Arith.Scl.Pack.sum
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 1)
                                                (Transcendence.Arith.Scl.Pack.ofLT
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (1 : ℝ))
                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                                    (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                  (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 69)
                                                    (Transcendence.Arith.Scl.Pack.atomM _p88))
                                                  (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 100)
                                                    (Transcendence.Arith.Scl.Pack.atomP _p87))
                                                  Transcendence.Arith.Scl.Rules.log_two_false.1))
                                              (Transcendence.Arith.Scl.Pack.mul (nat_lit 37)
                                                (Transcendence.Arith.Scl.Pack.ofLT Transcendence.Arith.Scl.RealTerm.zero
                                                  (1 : ℝ)
                                                  (Transcendence.Arith.Scl.Pack.zeroM
                                                    (Transcendence.Arith.Scl.Pack.envOf _p86))
                                                  _p89 Transcendence.Arith.Scl.Rules.one_rule)))
                                            (Eq.refl true)))))
                                    (Transcendence.Arith.Scl.Pack.mul (nat_lit 29514790517935282585574)
                                      (Transcendence.Arith.Scl.Pack.ofLT
                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) (1 : ℝ))
                                        (Transcendence.Arith.Scl.Rules.L false
                                          (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 18446744073709551616)
                                          (Transcendence.Arith.Scl.Pack.atomM _p81))
                                        _p84
                                        (Transcendence.Arith.Scl.RealTerm.notLe
                                          (Transcendence.Arith.Scl.Rules.L false
                                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616)
                                            (1 : ℝ))
                                          (Transcendence.Arith.Scl.revLe
                                            (Transcendence.Arith.Scl.RealTerm.le
                                              (Transcendence.Arith.Scl.Rules.L false
                                                (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616)
                                                (1 : ℝ)))
                                            (Transcendence.Arith.Scl.Rules.L false
                                              (Transcendence.Arith.Scl.Rules.L false
                                                (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                                            (Transcendence.Arith.Scl.RealTerm.add
                                              (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                                (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                                            (Transcendence.Arith.Scl.Rules.compareLe false false false (nat_lit 0)
                                              (nat_lit 64)
                                              (Transcendence.Arith.Scl.Rules.L false
                                                (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                                              (1 : ℝ)
                                              (Transcendence.Arith.Scl.chainWS Transcendence.Arith.Scl.RealTerm.zero _p2
                                                (Transcendence.Arith.Scl.Rules.L false
                                                  (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                                                (Transcendence.Arith.Scl.RealTerm.weaken
                                                  Transcendence.Arith.Scl.RealTerm.zero _p2
                                                  (Transcendence.Arith.Scl.Pack.concludeLT
                                                    Transcendence.Arith.Scl.RealTerm.zero _p2
                                                    (Transcendence.Arith.Scl.Pack.zeroP
                                                      (Transcendence.Arith.Scl.Pack.envOf _p22))
                                                    (Transcendence.Arith.Scl.Pack.atomM _p23) (nat_lit 0)
                                                    (Transcendence.Arith.Scl.Pack.sum
                                                      (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                          Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                          (Transcendence.Arith.Scl.Pack.zeroM
                                                            (Transcendence.Arith.Scl.Pack.envOf _p22))
                                                          (Transcendence.Arith.Scl.Pack.atomP _p24)
                                                          Transcendence.Arith.Scl.Rules.one_rule))
                                                      (Transcendence.Arith.Scl.Pack.ofLE
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576)
                                                          (1 : ℝ))
                                                        _p2
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 1048576)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p24))
                                                        (Transcendence.Arith.Scl.Pack.atomP _p23)
                                                        (Transcendence.Arith.Scl.Asym.costSpecs _p2 (nat_lit 1048576)
                                                            (1 : ℝ)
                                                            (Transcendence.Arith.Scl.Asym.envelopeLeft _p2
                                                              (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                                                                (1 : ℝ))
                                                              (Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576)
                                                                (2 : ℝ))
                                                              (Transcendence.Arith.Scl.Asym.envelopeLeft _p2 _p0 _p1
                                                                (Transcendence.Arith.Scl.RealTerm.reflex _p2)))).1))
                                                    (Eq.refl true)))
                                                (Transcendence.Arith.Scl.Asym.wideHead false _p2 (nat_lit 1)
                                                  (Transcendence.Arith.Scl.Rules.L false
                                                    (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                                                  (Transcendence.Arith.Scl.Asym.wideTail false _p2 (nat_lit 1)
                                                    (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                                                    (Transcendence.Arith.Scl.Asym.wideTail false _p2 (nat_lit 2)
                                                      (↑i : ℝ)
                                                      (id
                                                        (Transcendence.Shared.GenericPoint.Internal.here
                                                          (Transcendence.Arith.Scl.Asym.natTop false _p2 (nat_lit 3) ℕ
                                                            atTop (fun (x : ℕ) ↦ x)
                                                            (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                                          i genericMarker.1.2.1.1.2.1)))))))
                                            (Transcendence.Arith.Scl.Pack.concludeLT
                                              (Transcendence.Arith.Scl.RealTerm.add
                                                (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64)
                                                  (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))))
                                              (Transcendence.Arith.Scl.Rules.L false
                                                (Transcendence.Arith.Scl.Rules.L false
                                                  (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                                              (Transcendence.Arith.Scl.Pack.addP
                                                (Transcendence.Arith.Scl.Pack.atomP _p35)
                                                (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 64)
                                                  (Transcendence.Arith.Scl.Pack.atomP _p34)))
                                              (Transcendence.Arith.Scl.Pack.atomM _p33) (nat_lit 9)
                                              (Transcendence.Arith.Scl.Pack.sum
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                                    (Transcendence.Arith.Scl.Pack.ofLE
                                                      (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                                      Transcendence.Arith.Scl.RealTerm.zero
                                                      (Transcendence.Arith.Scl.Pack.atomM _p35)
                                                      (Transcendence.Arith.Scl.Pack.zeroP
                                                        (Transcendence.Arith.Scl.Pack.envOf _p32))
                                                      (Transcendence.Arith.Scl.RealTerm.eqLe
                                                        (Transcendence.Arith.Scl.Rules.L false (1 : ℝ))
                                                        Transcendence.Arith.Scl.RealTerm.zero
                                                        (Transcendence.Arith.Scl.Rules.log_one_rule false))))
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 63)
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10)
                                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (1 : ℝ))
                                                      (Transcendence.Arith.Scl.Pack.scaleM
                                                        (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)) (nat_lit 10)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p34))
                                                      (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 7) _p37)
                                                      (Transcendence.Arith.Scl.Pack.concludeLT
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10)
                                                          (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (1 : ℝ))
                                                        (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 10)
                                                          (Transcendence.Arith.Scl.Pack.atomP _p40))
                                                        (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 7)
                                                          (Transcendence.Arith.Scl.Pack.atomM _p41))
                                                        (nat_lit 9)
                                                        (Transcendence.Arith.Scl.Pack.ofLT
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100)
                                                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ)))
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (1 : ℝ))
                                                          (Transcendence.Arith.Scl.Pack.scaleM
                                                            (Transcendence.Arith.Scl.Rules.L false (2 : ℝ))
                                                            (nat_lit 100) (Transcendence.Arith.Scl.Pack.atomM _p40))
                                                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 70)
                                                            (Transcendence.Arith.Scl.Pack.atomP _p41))
                                                          Transcendence.Arith.Scl.Rules.log_two_false.2)
                                                        (Eq.refl true)))))
                                                (Transcendence.Arith.Scl.Pack.sum
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 9)
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) (1 : ℝ))
                                                      (Transcendence.Arith.Scl.Rules.L false
                                                        (Transcendence.Arith.Scl.Rules.L false
                                                          (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                                                      (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2097152)
                                                        (Transcendence.Arith.Scl.Pack.atomM _p36))
                                                      (Transcendence.Arith.Scl.Pack.atomP _p33)
                                                      (Transcendence.Arith.Scl.chainWS
                                                        (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152)
                                                          (1 : ℝ))
                                                        _p2
                                                        (Transcendence.Arith.Scl.Rules.L false
                                                          (Transcendence.Arith.Scl.Rules.L false
                                                            (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                                                        (Transcendence.Arith.Scl.Pack.concludeLE
                                                          (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152)
                                                            (1 : ℝ))
                                                          _p2
                                                          (Transcendence.Arith.Scl.Pack.scaleP (nat_lit 2097152)
                                                            (Transcendence.Arith.Scl.Pack.atomP _p47))
                                                          (Transcendence.Arith.Scl.Pack.atomM _p45) (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Pack.sum
                                                            (Transcendence.Arith.Scl.Pack.mul (nat_lit 1048575)
                                                              (Transcendence.Arith.Scl.Pack.ofLE
                                                                (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                                                  (1 : ℝ))
                                                                (2 : ℝ)
                                                                (Transcendence.Arith.Scl.Pack.scaleM (1 : ℝ) (nat_lit 2)
                                                                  (Transcendence.Arith.Scl.Pack.atomM _p47))
                                                                (Transcendence.Arith.Scl.Pack.atomP _p46)
                                                                (Transcendence.Arith.Scl.RealTerm.eqGe (2 : ℝ)
                                                                  (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2)
                                                                    (1 : ℝ))
                                                                  (Transcendence.Arith.Scl.Rules.Scale.linear (2 : ℝ)
                                                                    (1 : ℝ) false (nat_lit 2) (nat_lit 0)
                                                                    (Transcendence.Arith.Scl.Rules.Scale.nat
                                                                      (nat_lit 2))))))
                                                            (Transcendence.Arith.Scl.Pack.ofLE
                                                              (Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576)
                                                                (2 : ℝ))
                                                              _p2
                                                              (Transcendence.Arith.Scl.Pack.scaleM (2 : ℝ)
                                                                (nat_lit 1048576)
                                                                (Transcendence.Arith.Scl.Pack.atomM _p46))
                                                              (Transcendence.Arith.Scl.Pack.atomP _p45)
                                                              (Transcendence.Arith.Scl.Asym.costSpecs _p2
                                                                  (nat_lit 1048576) (2 : ℝ)
                                                                  (Transcendence.Arith.Scl.Asym.envelopeRight _p2
                                                                    (Transcendence.Arith.Scl.Asym.costOf
                                                                      (nat_lit 1048576) (1 : ℝ))
                                                                    (Transcendence.Arith.Scl.Asym.costOf
                                                                      (nat_lit 1048576) (2 : ℝ))
                                                                    (Transcendence.Arith.Scl.Asym.envelopeLeft _p2 _p0
                                                                      _p1
                                                                      (Transcendence.Arith.Scl.RealTerm.reflex
                                                                        _p2)))).1))
                                                          (Eq.refl true))
                                                        (Transcendence.Arith.Scl.Asym.wideHead false _p2 (nat_lit 0)
                                                          (Transcendence.Arith.Scl.Rules.L false
                                                            (Transcendence.Arith.Scl.Rules.L false
                                                              (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))))
                                                          (Transcendence.Arith.Scl.Asym.wideTail false _p2 (nat_lit 0)
                                                            (Transcendence.Arith.Scl.Rules.L false
                                                              (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ)))
                                                            (Transcendence.Arith.Scl.Asym.wideTail false _p2 (nat_lit 1)
                                                              (Transcendence.Arith.Scl.Rules.L false (↑i : ℝ))
                                                              (Transcendence.Arith.Scl.Asym.wideTail false _p2
                                                                (nat_lit 2) (↑i : ℝ)
                                                                (id
                                                                  (Transcendence.Shared.GenericPoint.Internal.here
                                                                    (Transcendence.Arith.Scl.Asym.natTop false _p2
                                                                      (nat_lit 3) ℕ atTop (fun (x : ℕ) ↦ x)
                                                                      (Transcendence.Arith.Scl.Asym.idTendsto ℕ atTop))
                                                                    i genericMarker.1.2.1.1.2.1)))))))))
                                                  (Transcendence.Arith.Scl.Pack.mul (nat_lit 20971071)
                                                    (Transcendence.Arith.Scl.Pack.ofLT
                                                      Transcendence.Arith.Scl.RealTerm.zero (1 : ℝ)
                                                      (Transcendence.Arith.Scl.Pack.zeroM
                                                        (Transcendence.Arith.Scl.Pack.envOf _p32))
                                                      _p37 Transcendence.Arith.Scl.Rules.one_rule))))
                                              (Eq.refl true)))))))))))
                          (Eq.refl true)))))))))
          (Eq.refl true)))
)
  filter_upwards [h] with B hB
  refine ⟨⟨I × Bool × Fin (4 * B),
    fun i x => (signedDigit (b.repr x i.1) i.2).val,
    fun i => coeff i.2 * b i.1,
    ?_, ?_, ?_, ?_⟩⟩
  · intro i x
    generalize signedDigit (b.repr x i.1) i.2 = z
    fin_cases z <;> simp
  · simpa using hB.2.1
  · intro x hx
    refine sum_signedDigit_basis b (4 * B) x ?_
    intro i
    exact_mod_cast ((hx.coord i).trans_lt hB.1)
  · intro i
    rw [← sub_add_cancel ((B : ℝ) ^ 2) C, ← zsmul_eq_mul]
    refine WidthLE.of_coord fun j => le_trans ?_ hB.2.2
    change |(b.repr (_ • b _) j : ℝ)| ≤ _
    rw [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    split
    · rw [smul_eq_mul, mul_one]
      exact_mod_cast coeff_abs i.2
    · simp

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
