-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugShellOuter
public import ChiralBand.Joint.PlugSeams

@[expose] public section

/-! The boundary parameterizations extend to closed embeddings of cylinders, `innerCollar` and
`outerCollar`. The outer one is equivariant (`outerCollar_equiv`). Their half-open parts are
open in the shell. -/
noncomputable section
namespace FreePlug
open Topology Metric LensTower
open scoped ComplexConjugate
open scoped unitInterval

def height (p : Shell) : I := p.val.2.1

@[fun_prop] theorem height_cont : Continuous height := by unfold height; fun_prop

theorem height_outer (x : L3) : height (outer x) = 1 :=
  (mem_outer_iff _).mp ⟨_,rfl⟩

def contracted : C(I,I) :=
  ⟨fun t => ⟨t.val / 3, by constructor <;> linarith [t.prop.1,t.prop.2]⟩,by fun_prop⟩

def reflected : C(I,I) :=
  ⟨fun t => ⟨1 - t.val / 3, by constructor <;> linarith [t.prop.1,t.prop.2]⟩,by fun_prop⟩

theorem cutoff_contracted (t : I) : cutoff (contracted t) = 0 := by
  change min 1 (max 0 (3*(t.val / 3) - 1)) = (0 : ℝ)
  rw [max_eq_left (by linarith [t.prop.2]),min_eq_right zero_le_one]

theorem cutoff_reflected (t : I) : cutoff (reflected t) = 1 := by
  change min 1 (max 0 (3*(1-t.val / 3) - 1)) = (1 : ℝ)
  exact min_eq_left (le_max_of_le_right (by linarith [t.prop.2]))

def slide (x : Shell) (t : I) (e : cutoff t = cutoff (height x)) : Shell :=
  ⟨(x.val.1,t,x.val.2.2),by
    change x.val.2.2 ^ 3 = rhs x.val.1 t
    rw [x.prop,rhs,rhs,e]
    rfl⟩

theorem slide_eq {x y : Shell} {s t : I} {a : cutoff s = cutoff (height x)}
    {b : cutoff t = cutoff (height y)} (k : height x = height y)
    (e : slide x s a = slide y t b) : x = y ∧ s = t :=
  ⟨Subtype.ext (Prod.ext (by have h' := (congrArg (fun z : Shell => z.val.1) e); exact h')
    (Prod.ext k (by have h' := (congrArg (fun z : Shell => z.val.2.2) e); exact h'))),congrArg height e⟩

def innerCollar : C(Seams × I,Shell) :=
  ⟨fun x => slide (seams inner x.1) (contracted x.2)
    ((cutoff_contracted _).trans cutoff_zero.symm),by
    unfold slide
    fun_prop⟩

def outerCollar : C(L3 × I,Shell) :=
  ⟨fun x => slide (outer x.1) (reflected x.2)
    (by rw [cutoff_reflected,height_outer,cutoff_one]),by
    unfold slide
    fun_prop⟩

theorem innerCollar_zero (x : Seams) : innerCollar (x,0) = seams inner x := by
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
  change (0:ℝ)/3 = 0
  norm_num

theorem outerCollar_zero (x : L3) : outerCollar (x,0) = outer x := by
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change reflected 0 = height (outer x)
  rw [height_outer]
  exact Subtype.ext (show 1 - (0:ℝ)/3 = 1 by norm_num)

theorem outerCollar_equiv (g : G) (h : H) (e : root h = (g.val : ℂ)^3) (x : L3) (t : I) :
    h • outerCollar (x,t) = outerCollar (rotate g x,t) := by
  have a := outer_equiv g h e x
  exact Subtype.ext (Prod.ext (by have h' := (congrArg (fun p : Shell => p.val.1) a); exact h')
    (Prod.ext rfl (by have h' := (congrArg (fun p : Shell => p.val.2.2) a); exact h')))

theorem innerCollar_closed : IsClosedEmbedding innerCollar := by
  apply innerCollar.continuous.isClosedEmbedding
  rintro ⟨⟨i,x⟩,s⟩ ⟨⟨j,y⟩,t⟩ e
  unfold innerCollar at e
  change slide (inner i x) (contracted s) ((cutoff_contracted _).trans cutoff_zero.symm) =
    slide (inner j y) (contracted t) ((cutoff_contracted _).trans cutoff_zero.symm) at e
  obtain ⟨f,k⟩ := slide_eq (x := inner i x) (y := inner j y) rfl e
  obtain ⟨rfl,rfl⟩ := (inner_eq_iff _ _ _ _).mp f
  refine Prod.ext rfl (Subtype.ext ?_)
  have := congrArg Subtype.val k
  change s.val / 3 = t.val / 3 at this
  linarith

theorem outerCollar_closed : IsClosedEmbedding outerCollar := by
  apply outerCollar.continuous.isClosedEmbedding
  rintro ⟨x,s⟩ ⟨y,t⟩ e
  change slide (outer x) (reflected s) (by rw [cutoff_reflected,height_outer,cutoff_one]) =
    slide (outer y) (reflected t) (by rw [cutoff_reflected,height_outer,cutoff_one]) at e
  obtain ⟨f,k⟩ := slide_eq ((height_outer x).trans (height_outer y).symm) e
  refine Prod.ext (outer_injective f) (Subtype.ext ?_)
  have := congrArg Subtype.val k
  change 1 - s.val / 3 = 1 - t.val / 3 at this
  linarith

theorem innerCollar_iff (p : Shell) : (∃ x t, t ≠ 1 ∧ innerCollar (x,t) = p) ↔
    (height p).val < 1/3 := by
  constructor
  · rintro ⟨x,t,h,rfl⟩
    change t.val/3 < 1/3
    have : t.val < 1 := lt_of_le_of_ne t.prop.2 (fun e => h (Subtype.ext e))
    linarith
  · intro e
    let t : I := ⟨3*(height p).val, by constructor <;> linarith [(height p).prop.1]⟩
    have h : contracted t = height p := Subtype.ext (show 3*(height p).val / 3 = _ by ring)
    let q := slide p 0 (by rw [← h,cutoff_contracted,cutoff_zero])
    obtain ⟨i,x,eq⟩ := (mem_inner_iff q).mpr rfl
    refine ⟨(i,x),t,?_,?_⟩
    · intro g
      have k : 3*(height p).val = 1 := congrArg Subtype.val g
      linarith
    · exact Subtype.ext (Prod.ext (by have h' := (congrArg (fun z : Shell => z.val.1) eq); exact h')
        (Prod.ext h (by have h' := (congrArg (fun z : Shell => z.val.2.2) eq); exact h')))

theorem outerCollar_iff (p : Shell) : (∃ x t, t ≠ 1 ∧ outerCollar (x,t) = p) ↔
    2/3 < (height p).val := by
  constructor
  · rintro ⟨x,t,h,rfl⟩
    change 2/3 < 1-t.val/3
    have : t.val < 1 := lt_of_le_of_ne t.prop.2 (fun e => h (Subtype.ext e))
    linarith
  · intro e
    let t : I := ⟨3*(1-(height p).val), by constructor <;> linarith [(height p).prop.2]⟩
    have h : reflected t = height p := Subtype.ext (show 1-3*(1-(height p).val) / 3 = _ by ring)
    let q := slide p 1 (by rw [← h,cutoff_reflected,cutoff_one])
    obtain ⟨x,eq⟩ := (mem_outer_iff q).mpr rfl
    refine ⟨x,t,?_,?_⟩
    · intro g
      have k : 3*(1-(height p).val) = 1 := congrArg Subtype.val g
      linarith
    · exact Subtype.ext (Prod.ext (by have h' := (congrArg (fun z : Shell => z.val.1) eq); exact h')
        (Prod.ext h (by have h' := (congrArg (fun z : Shell => z.val.2.2) eq); exact h')))

theorem innerCollar_open : IsOpen {p : Shell | ∃ x t, t ≠ 1 ∧ innerCollar (x,t) = p} := by
  simp_rw [innerCollar_iff]
  exact isOpen_lt (continuous_subtypeVal.comp height_cont) continuous_const

theorem outerCollar_open : IsOpen {p : Shell | ∃ x t, t ≠ 1 ∧ outerCollar (x,t) = p} := by
  simp_rw [outerCollar_iff]
  exact isOpen_lt continuous_const (continuous_subtypeVal.comp height_cont)

end FreePlug
