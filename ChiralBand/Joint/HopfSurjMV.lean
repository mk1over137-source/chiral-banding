-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JoinClass
public import ChiralBand.Joint.ShellBoundary

@[expose] public section

/-! Read the connecting map on an explicit lift through a short exact sequence. -/
noncomputable section
namespace Chiral.HopfSurj
open CategoryTheory CategoryTheory.Limits HomologicalComplex CapHomology
open Pinch Relative Orient Join LocalLift

variable {X : Type} [TopologicalSpace X] {S : ShortComplex Chain}
    (h : S.ShortExact) (φ : S.X₃ ⟶ chains (TopCat.of X)) [QuasiIsoAt φ 4]

def boundary₄ : H4 X ⟶ S.X₁.homology 3 :=
  (isoOfQuasiIsoAt φ 4).inv ≫ h.δ 4 3 rfl

theorem boundary₄_mono (a : IsZero (S.X₂.homology 4)) : Mono (boundary₄ h φ) := by
  have := h.mono_δ 4 3 rfl a
  unfold boundary₄
  infer_instance

variable (v : Q ⟶ S.X₂.X 4) (w : Q ⟶ S.X₁.X 3)
  (b : w ≫ S.f.f 3 = v ≫ S.X₂.d 4 3)

include b in
theorem lifted_cycle : (v ≫ S.g.f 4) ≫ S.X₃.d 4 3 = 0 := by
  rw [Category.assoc,S.g.comm,← Category.assoc,← b,Category.assoc,← comp_f,
    S.zero,zero_f,Limits.comp_zero]

include h b in
theorem boundary₄_eval (x : Cn X 4) (e : v ≫ S.g.f 4 ≫ φ.f 4 = x)
    (hw : w ≫ S.X₁.d 3 2 = 0) :
    boundary₄ h φ (ev X x) =
      (S.X₁.liftCycles w 2 (ChainComplex.next_nat_succ 2) hw ≫ S.X₁.homologyπ 3).hom 1 := by
  have k := lifted_cycle v w b
  let y := S.X₃.liftCycles (v ≫ S.g.f 4) 3 (ChainComplex.next_nat_succ 3) k ≫ S.X₃.homologyπ 4
  have eq : y ≫ h.δ 4 3 rfl =
      S.X₁.liftCycles w 2 (ChainComplex.next_nat_succ 2) hw ≫ S.X₁.homologyπ 3 := by
    unfold y
    rw [Category.assoc]
    exact h.δ_eq 4 3 rfl _ k v rfl w b 2 (ChainComplex.next_nat_succ 2)
  rw [← Category.assoc] at e
  subst x
  have hx : bd ((v ≫ S.g.f 4) ≫ φ.f 4) = 0 := by
    unfold bd
    rw [Category.assoc,φ.comm,← Category.assoc,k,Limits.zero_comp]
  have ey : y ≫ homologyMap φ 4 = fourClass _ hx := by
    unfold y fourClass
    rw [Category.assoc,homologyπ_naturality,← Category.assoc,liftCycles_comp_cyclesMap]
  have ee : fourClass _ hx ≫ boundary₄ h φ =
      S.X₁.liftCycles w 2 (ChainComplex.next_nat_succ 2) hw ≫ S.X₁.homologyπ 3 := by
    rw [← ey,Category.assoc,boundary₄]
    change y ≫ (isoOfQuasiIsoAt φ 4).hom ≫ _ = _
    rw [Iso.hom_inv_id_assoc,eq]
  rw [ev_cycle _ hx]
  exact ConcreteCategory.congr_hom ee (1 : ℚ)

end Chiral.HopfSurj
