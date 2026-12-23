-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.OrientLocal

@[expose] public section

/-! Fold the lower open half of the compactification into the upper one.
This gives a map missing a point, so its third homology pushforward is zero. -/
noncomputable section
namespace Chiral.Orient
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open SphereBand Relative CapHomology ChiralBand Topology Set

def north : Set Space := ((↑) : E3 → Space) '' {x | 0 < x 2}

theorem north_open : IsOpen north :=
  OnePoint.isOpen_image_coe.mpr (isOpen_lt continuous_const (by fun_prop))

theorem north_nonempty : north.Nonempty :=
  ⟨↑(!₂[0,0,1] : E3),_,show 0 < (!₂[0,0,1] : E3) 2 by simp,rfl⟩

theorem north_away {x : Space} (h : x ∈ north) : reflection x ∉ north := by
  obtain ⟨y,hy,rfl⟩ := h
  rintro ⟨z,hz,e⟩
  have h' : z = flipZ y := OnePoint.coe_injective e
  subst z
  have h₁ : 0 < y 2 := hy
  have h₂ : 0 < flipZ y 2 := hz
  simp [flipZ] at h₂
  linarith

theorem mirror_twice (x : Space) : reflection (reflection x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x => exact congrArg ((↑) : E3 → Space) (flipZ_invol x)

theorem fixed_equator {x : Space} (h : x ∉ north) (k : reflection x ∉ north) :
    x = reflection x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x =>
    have a : ¬0 < x 2 := fun hx => h ⟨x,hx,rfl⟩
    have b : ¬0 < flipZ x 2 := fun hx => k ⟨flipZ x,hx,rfl⟩
    simp [flipZ] at b
    have hz : x 2 = 0 := by linarith
    have e : x = flipZ x := by
      ext i
      fin_cases i <;> simp [flipZ,hz]
    exact congrArg ((↑) : E3 → Space) e

open scoped Classical in
def fold : C(Space,Space) where
  toFun x := if x ∈ north then x else reflection x
  continuous_toFun := by
    apply Continuous.if _ continuous_id reflection.continuous
    intro x hx
    change x ∈ frontier north at hx
    have n : x ∉ north := by simpa [north_open.interior_eq] using hx.2
    apply fixed_equator n
    intro hx'
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx.1 _ (north_open.preimage reflection.continuous) hx'
    exact north_away hy' hy

theorem fold_zero : homologyMap (inc fold) 3 = 0 := by
  classical
  obtain ⟨x,hx⟩ := north_nonempty
  have miss (y : Space) : fold y ≠ reflection x := by
    change (if y ∈ north then y else reflection y) ≠ reflection x
    split
    · intro e
      exact north_away hx (e ▸ ‹y ∈ north›)
    · intro e
      have he := congrArg reflection e
      rw [mirror_twice,mirror_twice] at he
      exact ‹y ∉ north› (he.symm ▸ hx)
  let g : C(Space,Cuts.puncture (reflection x)) :=
    ⟨fun y => ⟨fold y,miss y⟩,fold.continuous.subtype_mk _⟩
  have := (punctured (reflection x)).contractibleSpace
  have h : homologyMap (inc g) 3 = 0 :=
    (contractibleHomology (Cuts.puncture (reflection x)) 3 (by decide)).eq_of_tgt _ _
  change homologyMap (singular.map (TopCat.ofHom g ≫ Cuts.into (reflection x))) 3 = _
  rw [singular.map_comp,homologyMap_comp]
  exact (congrArg (fun f => f ≫ homologyMap (singular.map (Cuts.into (reflection x))) 3) h).trans
    Limits.zero_comp

end Chiral.Orient
