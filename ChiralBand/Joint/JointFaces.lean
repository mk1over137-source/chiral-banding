-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.JointAxis

@[expose] public section

/-! The radial strips descend through the circle quotient and exhaust an open collar. -/
noncomputable section
namespace Chiral.Joint
open Topology Set LensTower FreePlug PlanePatch
open scoped unitInterval

theorem move_cont (i : Fin 3) : Continuous (fun z : S3 × I => moved i z.1 z.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  have hw : Continuous (fun t : I => weight i t j) := by
    unfold weight
    split <;> fun_prop
  apply Continuous.mul (Complex.continuous_ofReal.comp (hw.comp continuous_snd))
  change Continuous (fun z : S3 × I => faceVec i z.1 j)
  unfold faceVec
  generalize j-i = k
  fin_cases k <;> simp <;> fun_prop

def faceBand : C(Seams × I,FreePlug.Plane) where
  toFun z := q (moved z.1.1 z.1.2 z.2)
  continuous_toFun := by
    let b : Fin 3 × S3 × I → Frame := fun p => moved p.1 p.2.1 p.2.2
    have h : Continuous b := continuous_prod_of_discrete_left.mpr move_cont
    exact FreePlug.quotient.continuous.comp
      (h.comp (Homeomorph.prodAssoc (Fin 3) S3 I).continuous)

theorem face_initial (z : Seams) : faceBand (z,0) = seams face z := by
  apply congrArg q (show moved z.1 z.2 0 = faceRep z.1 z.2 from ?_)
  apply Subtype.ext
  funext j
  have e : weight z.1 0 j = 1 := by
    by_cases h : j = z.1
    · rw [h]
      have a := axial z.1 0
      change _ = (4 - (0 : ℝ)) / 4 at a
      nlinarith [weight_pos z.1 0 z.1]
    have a := off_axis z.1 j h 0
    change _ = 1 + (0 : ℝ) at a
    nlinarith [weight_pos z.1 0 j]
  change (weight z.1 0 j : ℂ) * _ = _
  rw [e,Complex.ofReal_one,one_mul]

theorem face_unique (i : Fin 3) (x : S3) (t : I) (j : Fin 3)
    (h : 3 ≤ mag j (q (moved i x t)) ^ 2) : j = i := by
  by_contra e
  have b : mag i (q (moved i x t)) ^ 2 + mag j (q (moved i x t)) ^ 2 ≤ 5 :=
    frame_bound _ _ _ e
  linarith [moved_mag i x t,t.prop.2]

theorem weight_nonzero (i : Fin 3) (t : I) (j : Fin 3) : (weight i t j : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (weight_pos i t j).ne'

theorem face_inj : Function.Injective faceBand := by
  rintro ⟨⟨i,x⟩,s⟩ ⟨⟨j,y⟩,t⟩ e
  change q (moved i x s) = q (moved j y t) at e
  have u := face_unique i x s j (by rw [e,moved_mag]; linarith [t.prop.2])
  subst j
  have a : s = t := by
    have v := moved_mag i x s
    rw [e,moved_mag] at v
    exact Subtype.ext (by linarith)
  subst t
  obtain ⟨g,h⟩ := (qeq _ _).mp e
  refine Prod.ext (face_seams_injective ?_) rfl
  apply (qeq (faceRep i x) (faceRep i y)).mpr
  refine ⟨g,Subtype.ext ?_⟩
  funext k
  apply mul_left_cancel₀ (weight_nonzero i s k)
  change (weight i s k : ℂ) * ((g : ℂ) * _) = _
  rw [mul_left_comm]
  exact congrFun (congrArg Subtype.val h) k

theorem face_full (v : Frame) (i : Fin 3) (t : I) (h : ‖v.val i‖ ^ 2 = 4 - t.val) :
    ∃ x, q (moved i x t) = q v := by
  let w : Frame := ⟨_,shrunk i t v h⟩
  obtain ⟨x,hx⟩ := (face_range w i).mpr (shrink_axial i t v h)
  obtain ⟨g,hg⟩ := (qeq (faceRep i x) w).mp hx
  refine ⟨x,(qeq _ _).mpr ⟨g,Subtype.ext ?_⟩⟩
  funext k
  change (g : ℂ) * v.val k = (weight i t k : ℂ) * (faceRep i x).val k
  rw [← hg]
  change _ = (weight i t k : ℂ) * ((g : ℂ) * (v.val k / (weight i t k : ℂ)))
  rw [mul_left_comm,mul_div_cancel₀ _ (weight_nonzero i t k)]

theorem face_open : IsOpen {p | ∃ z t, t ≠ 1 ∧ faceBand (z,t) = p} := by
  have ho := isOpen_iUnion fun i : Fin 3 =>
    isOpen_lt (continuous_const (y := (3 : ℝ))) ((mag_cont i).pow 2)
  convert ho using 1
  ext p
  constructor
  · rintro ⟨⟨i,x⟩,t,ht,rfl⟩
    apply mem_iUnion.mpr
    refine ⟨i,show 3 < mag i (q (moved i x t)) ^ 2 from ?_⟩
    rw [moved_mag]
    have u : t.val < 1 := lt_of_le_of_ne t.prop.2 (fun e => ht (Subtype.ext e))
    linarith
  · intro hp
    obtain ⟨v,rfl⟩ := FreePlug.quotient.surjective p
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    change 3 < ‖v.val i‖ ^ 2 at hi
    have b := ((frame_iff _).mp v.prop).1 i
    let t : I := ⟨4 - ‖v.val i‖ ^ 2,by constructor <;> nlinarith [norm_nonneg (v.val i)]⟩
    obtain ⟨x,e⟩ := face_full v i t (by change _ = 4 - (4 - _); ring)
    exact ⟨(i,x),t,(show t < 1 from (show 4 - ‖v.val i‖ ^ 2 < 1 by linarith)).ne,e⟩

def faceSleeve : Sleeve (seams face) := ⟨faceBand,face_inj,face_initial,face_open⟩

end Chiral.Joint
