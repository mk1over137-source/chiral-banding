-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.GlueCoverBase
public import ChiralBand.Joint.CylinderProjection

@[expose] public section

/-! The map of double mapping cylinders induced by two compatible squares. -/
noncomputable section
namespace GlueCover
open Topology
open DoubleCyl
open scoped unitInterval

variable {L W L' W' : Type} [TopologicalSpace L] [TopologicalSpace W]
    [TopologicalSpace L'] [TopologicalSpace W']
variable {A A' : Type} [TopologicalSpace A] [TopologicalSpace A']
    {f' : C(L',W')} {f : C(L,W)} {q : C(L',L)} {p : C(W',W)}
    {g' : C(L',A')} {g : C(L,A)} {r : C(A',A)}
    (h : Cartesian f' f q p) (k : Cartesian g' g q r)

def project : C(D f' g', D f g) :=
  desc f' g' ⟨left f g ∘ p,(left_cont f g).comp p.continuous⟩
    ⟨right f g ∘ r,(right_cont f g).comp r.continuous⟩
    ⟨fun z => mid f g (q z.1,z.2),
      (mid_cont f g).comp ((q.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    (by intro l; simp [h.comm]) (by intro l; simp [k.comm])

@[simp] theorem project_left (w : W') : project h k (left f' g' w) = left f g (p w) := rfl
@[simp] theorem project_right (a : A') : project h k (right f' g' a) = right f g (r a) := rfl
@[simp] theorem project_mid (z : L' × I) :
    project h k (mid f' g' z) = mid f g (q z.1,z.2) := desc_mid _ _ _ _ _ _ _ _
@[simp] theorem project_center (l : L') (t : J) :
    project h k (center f' g' l t) = center f g (q l) t := by
  rw [← mid_center,project_mid]
  exact mid_center f g _ _

theorem over_left (x : D f' g') (w : W) :
    project h k x = left f g w → ∃ u, x = left f' g' u ∧ p u = w := by
  apply DoubleCyl.cases f' g' x
  · exact fun u e => ⟨u,rfl,Sum.inl.inj e⟩
  · intro a; rw [project_right]; simp [left,right]
  · intro l t; rw [project_center]; simp [center,left]

theorem over_right (x : D f' g') (a : A) :
    project h k x = right f g a → ∃ b, x = right f' g' b ∧ r b = a := by
  apply DoubleCyl.cases f' g' x
  · intro w; rw [project_left]; simp [left,right]
  · exact fun b e => ⟨b,rfl,Sum.inl.inj (Sum.inr.inj e)⟩
  · intro l t; rw [project_center]; intro e; cases Sum.inr.inj e

theorem over_center (x : D f' g') (l : L) (t : J) :
    project h k x = center f g l t → ∃ u, x = center f' g' u t ∧ q u = l := by
  apply DoubleCyl.cases f' g' x
  · intro w; rw [project_left]; simp [left,center]
  · intro a; rw [project_right]; intro e; cases Sum.inr.inj e
  · intro u s; rw [project_center]; intro e
    obtain ⟨hu,rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))
    exact ⟨u,rfl,hu⟩

@[simp] theorem level_project (z : D f' g') : level f g (project h k z) = level f' g' z := by
  apply DoubleCyl.cases f' g' z <;> simp

theorem preU : project h k ⁻¹' U f g = U f' g' := by
  ext z; simp [U]

theorem preV : project h k ⁻¹' V f g = V f' g' := by
  ext z; simp [V]

end GlueCover
