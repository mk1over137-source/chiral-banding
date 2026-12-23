-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PinchIso

@[expose] public section

/-! A second pinch separates the projective piece from the shell inside
the coned upper cap. Twice applying delay leaves a collar on which both
maps are constant. -/
noncomputable section
namespace Chiral.Pinch
open DoubleCyl FreePlug LensTower
open scoped unitInterval

abbrev shellOuter : C(L3,Cone (seams inner)) := (includeCap (seams inner)).comp outer
abbrev ShellCone := Cone shellOuter
abbrev PlaneCone := Cone (seams face)

def turnLeft : C(Upper,Cone (seams inner)) :=
  desc (seams inner) (seams face) (includeCap (seams inner))
    (ContinuousMap.const _ (vertex (seams inner)))
    ⟨fun z => mid (pt Seams) (seams inner) (z.1,delay (delay (σ z.2))),
      (mid_cont _ _).comp (continuous_fst.prodMk (delay.continuous.comp
        (delay.continuous.comp (unitInterval.continuous_symm.comp continuous_snd))))⟩
    (by intro z; simp [includeCap,rightIn])
    (by intro z; simp [vertex,pt])

def turnRight : C(Upper,PlaneCone) :=
  desc (seams inner) (seams face) (ContinuousMap.const _ (vertex (seams face)))
    (includeCap (seams face))
    ⟨fun z => mid (pt Seams) (seams face) (z.1,delay (delay z.2)),
      (mid_cont _ _).comp (continuous_fst.prodMk
        (delay.continuous.comp (delay.continuous.comp continuous_snd)))⟩
    (by intro z; simp [vertex,pt])
    (by intro z; simp [includeCap,rightIn])

def toShell : C(Cone rim,ShellCone) :=
  desc (pt L3) rim (ContinuousMap.const _ (vertex shellOuter))
    ((includeCap shellOuter).comp turnLeft)
    ⟨mid (pt L3) shellOuter,mid_cont _ _⟩
    (by intro x; rw [ContinuousMap.coe_mk,mid_zero]; rfl)
    (by intro x; rw [ContinuousMap.coe_mk,mid_one]; rfl)

def toPlane : C(Cone rim,PlaneCone) :=
  desc (pt L3) rim (ContinuousMap.const _ (vertex (seams face))) turnRight
    (ContinuousMap.const _ (vertex (seams face))) (fun _ => rfl) (fun _ => rfl)

def nestedLevel : C(Cone rim,I) :=
  desc (pt L3) rim (ContinuousMap.const _ 0)
    ⟨level (seams inner) (seams face),level_cont _ _⟩
    (ContinuousMap.const _ 0) (fun _ => rfl) (fun _ => rfl)

theorem delay_twice (t : I) (h : t.val < 3/4) : delay (delay t) = 0 :=
  delay_low (show max 0 (2*t.val-1) < 1/2 from max_lt (by norm_num) (by linarith))

abbrev outerPoint := includeCap shellOuter (vertex (seams inner))

theorem toShell_const (x : Cone rim) (h : 1/4 < (nestedLevel x).val) :
    toShell x = outerPoint := by
  revert h
  apply DoubleCyl.cases (pt L3) rim x
  · intro _ h; change (1:ℝ)/4 < 0 at h; norm_num at h
  · intro y
    change 1/4 < (level (seams inner) (seams face) y).val →
      includeCap shellOuter (turnLeft y) = outerPoint
    apply DoubleCyl.cases (seams inner) (seams face) y
    · intro _ h; change (1:ℝ)/4 < 0 at h; norm_num at h
    · intro _ _; rfl
    · intro z t h
      change 1/4 < t.val.val at h
      have e : (σ t.val).val < 3/4 := by change 1 - t.val.val < 3/4; linarith
      change includeCap shellOuter (mid (pt Seams) (seams inner)
        (z,delay (delay (σ t.val)))) = _
      rw [delay_twice _ e,mid_zero]; rfl
  · intro _ _ h; change (1:ℝ)/4 < 0 at h; norm_num at h

theorem toPlane_const (x : Cone rim) (h : (nestedLevel x).val < 3/4) :
    toPlane x = vertex (seams face) := by
  revert h
  apply DoubleCyl.cases (pt L3) rim x
  · intro _ _; rfl
  · intro y
    change (level (seams inner) (seams face) y).val < 3/4 →
      turnRight y = vertex (seams face)
    apply DoubleCyl.cases (seams inner) (seams face) y
    · intro _ _; rfl
    · intro _ h; change (1:ℝ) < 3/4 at h; norm_num at h
    · intro z t h
      change t.val.val < 3/4 at h
      change mid (pt Seams) (seams face) (z,delay (delay t.val)) = _
      rw [delay_twice _ h,mid_zero]; rfl
  · intro _ _ _; rfl

theorem nested_cover :
    ∃ (U V : Set (Cone rim)) (p : ShellCone) (q : PlaneCone),
      IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
      (∀ x ∈ U, toShell x = p) ∧ (∀ x ∈ V, toPlane x = q) := by
  have hc : Continuous (fun x => (nestedLevel x).val) :=
    continuous_subtypeVal.comp nestedLevel.continuous
  refine ⟨{x | 1/4 < (nestedLevel x).val},{x | (nestedLevel x).val < 3/4},_,_,
    isOpen_lt continuous_const hc,isOpen_lt hc continuous_const,?_,toShell_const,toPlane_const⟩
  rw [Set.eq_univ_iff_forall]
  intro x
  exact (lt_or_ge (1/4) (nestedLevel x).val).imp_right (fun h => by
    change (nestedLevel x).val < 3/4
    linarith)

end Chiral.Pinch
