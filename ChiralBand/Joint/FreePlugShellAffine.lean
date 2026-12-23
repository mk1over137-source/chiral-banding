-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.FreePlugShellOuter
public import ChiralBand.Joint.CapMeshSpheres

@[expose] public section

/-! The punctured affine A₂ smoothing uv = z³−1 admits three simple charts.
In the chart marked by r³ = 1, use (u,w) where z = r + uw. Then v = w·Q(z)
where Q(z)=z²+rz+r². The points with u=0, z≠r lie outside this chart. -/
noncomputable section
namespace FreePlug
open Topology Metric LensTower
open scoped ComplexConjugate
open scoped unitInterval
namespace A2
open Filter

abbrev X := {p : V × ℂ // p.1 ≠ 0 ∧ p.1 0 * p.1 1 = p.2^3 - 1}
abbrev P := CapHomology.Cuts.puncture (0 : V)
abbrev U := CapHomology.Cuts.puncture (0 : ℂ)
abbrev u (x : X) := x.val.1 0
abbrev v (x : X) := x.val.1 1
abbrev z (x : X) := x.val.2

theorem veq {x y : V} (a : x 0 = y 0) (b : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact a
  · exact b

theorem xeq {x y : X} (a : u x = u y) (b : v x = v y) (c : z x = z y) : x = y :=
  Subtype.ext (Prod.ext (veq a b) c)

def Q (r : H) (y : ℂ) := y^2 + root r*y + root r^2

theorem Q_factor (r : H) (y : ℂ) : (y - root r) * Q r y = y^3 - 1 := by
  unfold Q
  linear_combination -(root_cube r)

theorem Q_ne (r : H) : Q r (root r) ≠ 0 := by
  have h : root r ≠ 0 := Units.ne_zero r.val.val
  rw [show Q r (root r) = 3 * root r ^ 2 by unfold Q; ring]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ h)

def panel (r : H) : Set X := {x | u x ≠ 0 ∨ Q r (z x) ≠ 0}

theorem panel_open (r : H) : IsOpen (panel r) := by
  exact (isOpen_ne_fun (by unfold u; fun_prop) continuous_const).union
    (isOpen_ne_fun (by unfold Q z; fun_prop) continuous_const)

theorem mem_panel (r : H) (x : X) : x ∈ panel r ↔ u x ≠ 0 ∨ z x = root r := by
  constructor
  · rintro (h|h)
    · exact .inl h
    by_cases k : u x = 0
    · right
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp _).resolve_right h
      rw [Q_factor]
      exact (show u x * v x = _ from x.prop.2).symm.trans (by rw [k,zero_mul])
    · exact .inl k
  · rintro (h|h)
    · exact .inl h
    · right; rw [h]; exact Q_ne _

def common : Set X := {x | u x ≠ 0}

theorem intersection {r s : H} (h : r ≠ s) : panel r ∩ panel s = common := by
  ext x
  simp only [Set.mem_inter_iff, mem_panel, common, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a,b⟩ c
    exact h (root_inj ((a.resolve_left (not_not.mpr c)).symm.trans
      (b.resolve_left (not_not.mpr c))))
  · exact fun e => ⟨.inl e,.inl e⟩

def Z (r : H) (y : P) := root r + y.val 0 * y.val 1

def fromPair (r : H) (y : P) : ↥(panel r) := by
  let a := y.val 0
  let b := y.val 1 * Q r (Z r y)
  have h : (!₂[a,b] : V) ≠ 0 := by
    intro e
    have k : y.val 0 = 0 := congrArg (fun f : V => f 0) e
    have l : b = 0 := congrArg (fun f : V => f 1) e
    have j : Z r y = root r := by simp [Z,k]
    exact y.prop (veq k ((mul_eq_zero.mp l).resolve_right (by rw [j]; exact Q_ne _)))
  refine ⟨⟨(!₂[a,b],Z r y),h,?_⟩,?_⟩
  · change y.val 0 * (y.val 1 * Q r (Z r y)) = Z r y ^ 3 - 1
    rw [← Q_factor r, ← mul_assoc]
    congr 1
    unfold Z
    ring
  · rw [mem_panel]
    change y.val 0 ≠ 0 ∨ Z r y = root r
    by_cases e : y.val 0 = 0
    · right; simp [Z,e]
    · exact .inl e

theorem fromPair_cont (r : H) : Continuous (fromPair r) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun y : P => y.val 0)
      fun_prop
    · change Continuous (fun y : P => y.val 1 * Q r (Z r y))
      unfold Q Z
      fun_prop
  · unfold Z
    fun_prop

def w (r : H) (x : X) : ℂ :=
  if u x = 0 then v x / Q r (z x) else (z x - root r)/u x

theorem w_of_Q (r : H) (x : X) (e : Q r (z x) ≠ 0) :
    w r x = v x / Q r (z x) := by
  unfold w
  split
  · rfl
  · rename_i h
    rw [div_eq_div_iff h e,Q_factor,mul_comm (v x)]
    exact x.prop.2.symm

theorem w_cont (r : H) : Continuous (fun x : ↥(panel r) => w r x.val) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases x.prop with h|h
  · have c : Continuous (fun p : ↥(panel r) => u p.val) := by unfold u; fun_prop
    have d : Continuous (fun p : ↥(panel r) => z p.val - root r) := by unfold z; fun_prop
    apply (d.continuousAt.div c.continuousAt h).congr_of_eventuallyEq
    filter_upwards [c.continuousAt.eventually_ne h] with y hy
    simp [w,hy]
  · have c : Continuous (fun p : ↥(panel r) => Q r (z p.val)) := by unfold Q z; fun_prop
    have d : Continuous (fun p : ↥(panel r) => v p.val) := by unfold v; fun_prop
    apply (d.continuousAt.div c.continuousAt h).congr_of_eventuallyEq
    filter_upwards [c.continuousAt.eventually_ne h] with y hy
    exact w_of_Q _ _ hy

theorem wu (r : H) (x : ↥(panel r)) : root r + u x.val * w r x.val = z x.val := by
  by_cases h : u x.val = 0
  · rw [h,zero_mul,add_zero]
    exact (((mem_panel _ _).mp x.prop).resolve_left (not_not.mpr h)).symm
  rw [w,ite_eq_right h,mul_div_cancel₀ _ h]
  ring

theorem wv (r : H) (x : ↥(panel r)) : w r x.val * Q r (z x.val) = v x.val := by
  rcases x.prop with h|h
  · apply mul_left_cancel₀ h
    rw [← mul_assoc, show u x.val * w r x.val = z x.val - root r from by
      linear_combination wu r x, Q_factor]
    exact x.val.prop.2.symm
  · rw [w_of_Q _ _ h,div_mul_cancel₀ _ h]

def toPair (r : H) (x : ↥(panel r)) : P :=
  ⟨!₂[u x.val,w r x.val],by
    intro e
    have k : u x.val = 0 := congrArg (fun f : V => f 0) e
    have l : w r x.val = 0 := congrArg (fun f : V => f 1) e
    exact x.val.prop.1 (veq k (by change v x.val = 0; rw [← wv r x,l,zero_mul]))⟩

theorem toPair_cont (r : H) : Continuous (toPair r) := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun x : ↥(panel r) => u x.val)
    unfold u
    fun_prop
  · exact w_cont r

def chart (r : H) : ↥(panel r) ≃ₜ P where
  toFun := toPair r
  invFun := fromPair r
  continuous_toFun := toPair_cont r
  continuous_invFun := fromPair_cont r
  left_inv x := by
    refine Subtype.ext (xeq rfl ?_ (wu r x))
    change w r x.val * Q r (root r + u x.val * w r x.val) = v x.val
    rw [wu,wv]
  right_inv y := by
    refine Subtype.ext (veq rfl ?_)
    change w r (fromPair r y).val = y.val 1
    unfold w
    change (if y.val 0 = 0 then (y.val 1 * Q r (Z r y)) / Q r (Z r y)
      else (Z r y - root r) / y.val 0) = y.val 1
    split
    · rename_i h
      rw [show Z r y = root r by simp [Z,h],mul_div_cancel_right₀ _ (Q_ne r)]
    · rename_i h
      rw [Z,add_sub_cancel_left,mul_div_cancel_left₀ _ h]

end A2
end FreePlug
