-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ProjLines
public import ChiralBand.Joint.ProjChart

@[expose] public section

/-! The two affine charts of the projective line in the punctured plane (`affine`).
Their overlap is identified with the punctured complex plane in
Joint/ProjHomology.lean. -/
noncomputable section
namespace Chiral.Pinch.Proj
open FreePlug FreePlug.Surfaces PlanePatch Topology
open scoped ComplexConjugate

def side (b : Bool) : Fin 3 := if b then 0 else 2

def left (b : Bool) : Set ↥line := {x | entry (side b) (side b) x.val ≠ 0}

theorem left_open (b : Bool) : IsOpen (left b) :=
  isOpen_ne_fun ((entry_cont _ _).comp continuous_subtypeVal) continuous_const

theorem window (b : Bool) (v : Frame) (h : q v ∈ line) :
    (⟨q v,h⟩ : ↥line) ∈ left b ↔ v.val (side b) ≠ 0 := by
  change conj (v.val (side b)) * v.val (side b) ≠ 0 ↔ _
  simp

theorem windows : left false ∪ left true = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨x,hx⟩
  obtain ⟨v,rfl⟩ := FreePlug.quotient.surjective x
  rw [Set.mem_union,window,window]
  change v.val 2 ≠ 0 ∨ v.val 0 ≠ 0
  by_contra! h
  have k := (mem_line v).mp hx
  rw [Fin.sum_univ_three,h.1,h.2,zero_add,add_zero] at k
  apply frame_ne_zero v
  funext i
  fin_cases i <;> first | exact h.1 | exact h.2 | exact k

def linearLift (b : Bool) (z : ℂ) : F :=
  let r := raw (z+1,-(z+1))
  if b then ![r 2,r 1,r 0] else r

theorem linear_sum (b : Bool) (z : ℂ) : ∑ j, linearLift b z j = 0 := by
  cases b <;> simp [linearLift,raw,Fin.sum_univ_three] <;> ring

theorem linear_len (b : Bool) (z : ℂ) : ∑ j, ‖linearLift b z j‖^2 = 5 := by
  have h := length_raw (z+1,-(z+1))
  cases b
  · exact h
  · rw [Fin.sum_univ_three] at h ⊢
    change ‖raw (z+1,-(z+1)) 2‖^2 + ‖raw (z+1,-(z+1)) 1‖^2 +
      ‖raw (z+1,-(z+1)) 0‖^2 = 5
    linarith

def affineFrame (b : Bool) (z : ℂ) : Frame :=
  lineRep (linearLift b z) (linear_sum b z) (linear_len b z)

theorem affine_cont (b : Bool) : Continuous (affineFrame b) := by
  have c := continuous_raw.comp (show Continuous (fun z : ℂ => (z+1,-(z+1))) by fun_prop)
  change Continuous (fun z => (⟨linearLift b z,_⟩ : Frame))
  apply Continuous.subtype_mk
  cases b
  · exact c
  · have d (k : Fin 3) : Continuous (fun z : ℂ => raw (z+1,-(z+1)) k) :=
      (continuous_apply k).comp c
    apply continuous_pi
    intro j
    fin_cases j
    · exact d 2
    · exact d 1
    · exact d 0

theorem primary (b : Bool) (z : ℂ) :
    (affineFrame b z).val (side b) = scale (z+1,-(z+1)) := by cases b <;> rfl

theorem secondary (b : Bool) (z : ℂ) :
    (affineFrame b z).val (side (!b)) = ↑(scale (z+1,-(z+1))) * z := by
  cases b <;> simp [affineFrame,lineRep,side,linearLift,raw]

theorem primary_ne (b : Bool) (z : ℂ) : (affineFrame b z).val (side b) ≠ 0 :=
  (primary b z).trans_ne (Complex.ofReal_ne_zero.mpr (scale_pos _).ne')

def put (b : Bool) (z : ℂ) : ↥(left b) :=
  ⟨⟨q (affineFrame b z),(mem_line _).mpr (linear_sum b z)⟩,
    (window b _ _).mpr (primary_ne b z)⟩

def get (b : Bool) (x : ↥(left b)) : ℂ :=
  entry (side b) (side (!b)) x.val.val / entry (side b) (side b) x.val.val

theorem get_q (b : Bool) (x : ↥(left b)) (v : Frame) (hv : q v = x.val.val) :
    get b x = v.val (side (!b)) / v.val (side b) := by
  have h : entry (side b) (side b) x.val.val ≠ 0 := x.prop
  unfold get
  rw [← hv] at h ⊢
  change conj (v.val (side b)) * v.val (side (!b)) /
    (conj (v.val (side b)) * v.val (side b)) = _
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul h)

theorem get_put (b : Bool) (z : ℂ) : get b (put b z) = z := by
  rw [get_q b _ (affineFrame b z) rfl,primary,secondary,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (scale_pos _).ne')]

theorem get_inj (b : Bool) : Function.Injective (get b) := by
  intro x y e
  obtain ⟨v,hv⟩ := FreePlug.quotient.surjective x.val.val
  obtain ⟨w,hw⟩ := FreePlug.quotient.surjective y.val.val
  have ax : entry (side b) (side b) x.val.val ≠ 0 := x.prop
  have ay : entry (side b) (side b) y.val.val ≠ 0 := y.prop
  rw [← hv] at ax
  rw [← hw] at ay
  have hn : v.val (side b) ≠ 0 := right_ne_zero_of_mul ax
  have hk : w.val (side b) ≠ 0 := right_ne_zero_of_mul ay
  rw [get_q _ _ _ hv,get_q _ _ _ hw] at e
  replace e := (div_eq_div_iff hn hk).mp e
  have s := (mem_line v).mp (hv.symm ▸ x.val.prop)
  have t := (mem_line w).mp (hw.symm ▸ y.val.prop)
  rw [Fin.sum_univ_three] at s t
  apply Subtype.ext
  apply Subtype.ext
  rw [← hv,← hw]
  apply planeIn_injective
  apply (Projectivization.mk_eq_mk_iff' ℂ v.val w.val (frame_ne_zero v)
    (frame_ne_zero w)).mpr
  refine ⟨v.val (side b) / w.val (side b),?_⟩
  funext i
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [div_mul_eq_mul_div,div_eq_iff hk,mul_comm]
  cases b <;> fin_cases i <;> simp [side] at e ⊢
  all_goals first | exact e.symm | exact mul_comm _ _ | skip
  · linear_combination v.val 2 * t - w.val 2 * s + e
  · linear_combination v.val 0 * t - w.val 0 * s + e

def affine (b : Bool) : ℂ ≃ₜ ↥(left b) where
  toFun := put b
  invFun := get b
  left_inv := get_put b
  right_inv x := get_inj b (get_put b _)
  continuous_toFun := ((FreePlug.quotient.continuous.comp (affine_cont b)).subtype_mk _).subtype_mk _
  continuous_invFun := by
    unfold get
    apply Continuous.div _ _ (fun x => x.prop)
    · exact (entry_cont _ _).comp (continuous_subtypeVal.comp continuous_subtypeVal)
    · exact (entry_cont _ _).comp (continuous_subtypeVal.comp continuous_subtypeVal)

end Chiral.Pinch.Proj
