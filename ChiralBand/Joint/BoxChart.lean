-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.AnnularLift
public import ChiralBand.Joint.BoxFilling

@[expose] public section

/-! Restriction of an actual lens projection and its transport into the
cylinder. All sheet counts are consequences of the explicit lens model. -/
noncomputable section
namespace Chiral.SmoothData
open SphereBand LensTower MatchBoundary Topology Set
open CapHomology (S1)
open scoped unitInterval

variable {R : SmoothData} {p : C(L9,Space)} {K : Set Space}

structure MarkedBox (R : SmoothData) (K : Set Space) where
  e : Pillow.Ball ≃ₜ ↥R.ball
  wall : ∀ x, (e x).val ∈ R.exterior ↔ x ∈ Pillow.wall
  branches : ∀ x, (e x).val ∈ K ↔ x ∈ Pillow.branch

namespace MarkedBox
variable (B : MarkedBox R K) (p : C(L9,Space))

def q : C(↥(p ⁻¹' R.ball), Pillow.Ball) :=
  ⟨fun x ↦ B.e.symm (cut p R.ball x),B.e.symm.continuous.comp (cut p R.ball).continuous⟩

theorem eq_iff (x : ↥(p ⁻¹' R.ball)) (y : Pillow.Ball) :
    B.q p x = y ↔ p x.val = (B.e y).val :=
  B.e.symm_apply_eq.trans Subtype.ext_iff

def fibreMap (y : Pillow.Ball) :
    ↥(B.q p ⁻¹' {y}) ≃ ↥(p ⁻¹' {(B.e y).val}) where
  toFun x := ⟨x.val.val,(B.eq_iff p _ y).mp x.property⟩
  invFun x := by
    have h : p x.val = (B.e y).val := x.property
    have hx : p x.val ∈ R.ball := by rw [h]; exact (B.e y).property
    exact ⟨⟨x.val,hx⟩,(B.eq_iff p _ _).mpr h⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cover (hp : IsDouble K p) :
    IsCoveringMap (cut (B.q p) Pillow.branchᶜ) := by
  apply IsCoveringMapOn.isCoveringMap_restrictPreimage
  apply ((hp.2.2.1.restrictPreimage R.ball).homeomorph_comp B.e.symm).mono
  exact fun y hy ↦ (not_congr (B.branches y)).mpr hy

theorem sliced (hp : IsDouble K p) (hs : Pillow.Slice (B.q p)) :
    ∃ T : TorusBox R p, ∀ x, p (T.a x).val = (B.e (Pillow.proj x)).val := by
  have : CompactSpace ↥(p ⁻¹' R.ball) :=
    isCompact_iff_compactSpace.mp (R.closedBall.preimage p.continuous).isCompact
  have hq := B.cover p hp
  obtain ⟨hu,_,_,ho,ht,_⟩ := hp
  have onto : Function.Surjective (B.q p) := by
    intro y
    obtain ⟨x,hx⟩ := hu.surjective (B.e y).val
    exact ⟨⟨x,show p x ∈ R.ball by rw [hx]; exact (B.e y).property⟩,(B.eq_iff p _ _).mpr hx⟩
  have one (y : Pillow.Ball) (hy : y ∉ Pillow.branchᶜ)
      (x z : ↥(p ⁻¹' R.ball)) (hx : B.q p x = y) (hz : B.q p z = y) : x = z := by
    have h := ho _ ((B.branches y).mpr (not_not.mp hy))
    have hu := (Nat.card_eq_one_iff_unique.mp ((Nat.card_congr (B.fibreMap p y)).trans h)).1
    exact congrArg Subtype.val (hu.elim ⟨x,hx⟩ ⟨z,hz⟩)
  have two (y : ↥(Pillow.branchᶜ : Set Pillow.Ball)) :
      Nat.card (cut (B.q p) Pillow.branchᶜ ⁻¹' {y}) = 2 :=
    (Nat.card_congr (fibres _ _ _)).trans ((Nat.card_congr (B.fibreMap p y.val)).trans
      (ht _ ((not_congr (B.branches _)).mpr y.property)))
  obtain ⟨a,ha⟩ := Pillow.extendSlice _ hs onto one hq two
  have hh (x : Pillow.Solid) := (B.eq_iff p (a x) _).mp (ha x)
  refine ⟨⟨a,?_⟩,hh⟩
  intro s t r
  rw [hh,B.wall,Pillow.polar_wall]

end MarkedBox
end Chiral.SmoothData
