-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Law.Trace
public import ChiralBand.Law.Rules
public import ChiralBand.Joint.Principal

@[expose] public section

/-! The turns of the capped cover, and how the glued functions behave under them. -/

noncomputable section

namespace Chiral.Fit

open Topology LensTower LensTower.Cyclic FreePlug GlueCover DoubleCyl Chiral.Cap Chiral.Cap.Principal
  Chiral.Carrier Chiral.Generic Chiral.Lifts Chiral.Begin
open scoped ComplexConjugate unitInterval

variable (R : SmoothData) {b : R.surgery.trace.W}
  (χ : FundamentalGroup R.surgery.trace.W b →* Deck) (hs : Function.Surjective χ)

/-- The value of the character on the circle at the end `i`. -/
theorem seam_root (i : Fin 2) : ∃ g : G, IsPrimitiveRoot (((g.val : ℂˣ) : ℂ) ^ 3) 3 ∧
    ∀ x, seamHom R χ hs i generator • x = spin g x := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (seamHom R χ hs i generator)
  refine ⟨g, ?_, fun x ↦ ?_⟩
  · have three : (((g.val : ℂˣ) : ℂ) ^ 3) ^ 3 = 1 := by rw [← pow_mul]; exact mem_nine g
    have one : ((g.val : ℂˣ) : ℂ) ^ 3 ≠ 1 := fun k ↦ by
      have := (mem_H g).2 k
      rw [← QuotientGroup.eq_one_iff, hg, ← (seamHom R χ hs i).map_one] at this
      exact generator_ne (seam_inj R χ hs i this)
    exact IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime three one)
  · obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective x
    rw [← hg]
    exact smul_q3 g x

theorem gen_cases (k : Deck) : k = 1 ∨ k = generator ∨ k = generator ^ 2 := by
  revert k; decide

theorem gen_pow (i j : Fin 3) (h : generator ^ (i : ℕ) = generator ^ (j : ℕ)) : i = j := by
  revert i j; decide

theorem drop_onto : Function.Surjective (drop R.surgery.trace χ) := fun x ↦ by
  have h : Nat.card (pr χ ⁻¹' {x}) ≠ 0 := by rw [Cyclic.degree]; decide
  obtain ⟨z, hz⟩ := (Nat.card_pos_iff.1 (Nat.pos_of_ne_zero h)).1
  exact ⟨z, hz⟩

/-- The lifted handle data of the trace. -/
theorem data {g : G} (hg : ∀ x, seamHom R χ hs 0 generator • x = spin g x) :
    Data (R.surgery.trace.A false) (drop R.surgery.trace χ) Begin.lens (ends R χ hs 0)
      (shift R χ generator) (spin g) where
  cov := HandleChart.cyclicCover (R.surgery.trace.A false) χ
  square := edge R χ hs 0
  above _ := rfl
  turn := spin_lens g
  free x h := generator_ne (shift_cancel R χ x (h.trans (shift_one R χ x).symm))
  three x := by
    rw [← shift_mul, ← shift_mul]
    exact (congrArg (fun k ↦ shift R χ k x) (by decide)).trans (shift_one R χ x)
  fibre := by
    intro x y h
    have e : x = shift R χ (x.tag * y.tag⁻¹) y := by
      obtain ⟨p, s⟩ := x
      obtain ⟨q, r⟩ := y
      obtain rfl : p = q := h
      simp [shift]
    rcases gen_cases (x.tag * y.tag⁻¹) with k | k | k <;> rw [k] at e
    · exact .inl (e.trans (shift_one R χ y))
    · exact .inr (.inl e)
    · rw [pow_two, shift_mul] at e
      exact .inr (.inr e)
  comm x := by rw [← hg, end_shift]

/-- The three turns. -/
def turns (j : Fin 3) : Top R χ hs → Top R χ hs := step R χ hs (generator ^ (j : ℕ))

theorem turns_ok : Turns (projection R χ hs) (turns R χ hs) where
  cont j := (step R χ hs _).continuous
  foot j y := step_preserves R χ hs _ y
  all y x h := by
    obtain ⟨k, hk⟩ := (fiber R χ hs x y).1 h.symm
    rcases gen_cases k with rfl | rfl | rfl
    · exact ⟨0, hk⟩
    · exact ⟨1, by rw [turns, Fin.val_one, pow_one]; exact hk⟩
    · exact ⟨2, hk⟩
  one i j y h := gen_pow i j (step_free R χ hs y h)

variable {R χ hs} {u : C(Total χ, ℂ)} {c : Fin 2 → ℂ ≃L[ℝ] ℂ} {f Z : Fin 2 → Pl → ℂ} {η ω : ℂ}
  (h : ∀ i, Lip η (f i) (Z i)) (hη : η ^ 3 = 1) {g : Fin 2 → G}
  (hg : ∀ i x, seamHom R χ hs i generator • x = spin (g i) x)

include hg in
/-- The turn of the free cap at the end `i`. -/
theorem plug_root (i : Fin 2) : root (plugHom R χ hs i generator) = (((g i).val : ℂˣ) : ℂ) ^ 3 := by
  have h1 : (1 : ℂ) ^ 3 = 1 := one_pow 3
  obtain ⟨x, hx⟩ : ∃ x : S3, cap 1 (place x 1) ≠ 0 := by
    have p0 : ((1, 0) : Pl) ≠ 0 := fun k ↦ one_ne_zero (congrArg Prod.fst k)
    refine ⟨dir (1, 0), fun k ↦ ?_⟩
    have q0 := place_ne (dir (1, 0)) one_pos
    have q2 : (place (dir (1, 0)) 1).2 = 0 := by
      rw [place, spot_dir p0]; simp
    rw [cap, CapForm.low, cub, q2] at k
    have k' : (place (dir (1, 0)) 1).1 ^ 3 = 0 := by simpa using k
    exact q0 (Prod.ext (pow_eq_zero_iff (by decide) |>.1 k') q2)
  have e := rim_shift R χ hs i generator (q3 x)
  rw [hg i, spin_q3] at e
  have := congrArg (plug h1) e
  rw [plug_smul, rim_value, rim_value, place_smul] at this
  have w := cap_weight 1 _ (mem_nine (g i)) (place x 1)
  exact mul_right_cancel₀ hx (this.symm.trans w)

include hg in
/-- The glued function has weight one. -/
theorem glob_step (hu : ∀ x, u (shift R χ generator x) = ω * u x)
    (hc : ∀ i v, c i ((((g i).val : ℂˣ) : ℂ) ^ 3 * v) = ω * c i v) (y : Top R χ hs) :
    glob (both (ends R χ hs)) u c h hη (step R χ hs generator y) =
      ω * glob (both (ends R χ hs)) u c h hη y := by
  refine DoubleCyl.cases (P := fun y ↦ glob (both (ends R χ hs)) u c h hη (step R χ hs generator y) =
      ω * glob (both (ends R χ hs)) u c h hη y) _ _ y hu ?_ ?_
  · rintro ⟨i, a⟩
    change c i (plug hη (plugHom R χ hs i generator • a)) = ω * c i (plug hη a)
    rw [plug_smul, plug_root hg, hc]
  · rintro ⟨i, x⟩ t
    obtain ⟨x, rfl⟩ := covering3.toIsQuotientMap.surjective x
    rw [step_center, ← mid_center, ← mid_center]
    change glob _ u c h hη (mid _ _ ((i, seamHom R χ hs i generator • q3 x), t.val)) = _
    rw [hg i, spin_q3, glob_mid, glob_mid]
    have a := mem_nine (g i)
    rw [Generic.band, Generic.band]
    split_ifs with l
    · have e1 : (both (ends R χ hs)) (i, q3 (g i • x)) =
          shift R χ generator (both (ends R χ hs) (i, q3 x)) := by
        change ends R χ hs i (q3 (g i • x)) = shift R χ generator (ends R χ hs i (q3 x))
        rw [← end_shift, hg i, spin_q3]
      have e2 : f i (spot (g i • x)) = (((g i).val : ℂˣ) : ℂ) ^ 3 * f i (spot x) :=
        (h i).weight_f _ a (spot x)
      rw [e1, hu, e2, hc]
      ring
    · have e2 : Z i (place (g i • x) t.val) = (((g i).val : ℂˣ) : ℂ) ^ 3 * Z i (place x t.val) := by
        rw [place_smul]; exact (h i).weight_Z _ a (place x t.val)
      rw [e2, hc]

end Chiral.Fit
