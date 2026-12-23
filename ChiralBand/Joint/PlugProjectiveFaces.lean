-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.PlugFaces
public import ChiralBand.Joint.PlugSeams

@[expose] public section

/-! The three attaching faces are disjoint and together cover the locus
where the constraint on a projective coordinate is sharp. -/
noncomputable section
namespace FreePlug
open Topology LensTower Metric
open scoped ComplexConjugate

theorem face_main (i : Fin 3) (x : S3) : faceVec i x i = 2 := by
  fin_cases i <;> rfl

theorem face_first (i : Fin 3) (x : S3) : faceVec i x (i+1) = x.val 0 := by
  fin_cases i <;> rfl

theorem face_second (i : Fin 3) (x : S3) : faceVec i x (i+2) = x.val 1 := by
  fin_cases i <;> rfl

theorem only_face (i : Fin 3) (x : S3) (j : Fin 3) (h : ‖faceVec i x j‖ = 2) : j = i := by
  have b (k : Fin 2) : ‖x.val k‖ ≤ 1 := (PiLp.norm_apply_le x.val k).trans_eq
    (mem_sphere_zero_iff_norm.mp x.prop)
  have t : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> decide
  rcases t with e | rfl | rfl
  · exact e
  · rw [face_first] at h
    linarith [b 0]
  · rw [face_second] at h
    linarith [b 1]

theorem face_seams_injective : Function.Injective (seams face) := by
  intro a b e
  change Fin 3 × S3 at a b
  rcases a with ⟨i,x⟩
  rcases b with ⟨j,y⟩
  obtain ⟨u,hu⟩ := (qeq (faceRep i x) (faceRep j y)).mp e
  have h (k : Fin 3) : (u : ℂ) * faceVec j y k = faceVec i x k :=
    congrFun (congrArg Subtype.val hu) k
  have eq : j = i := only_face i x j (by rw [← h,face_main,norm_mul,u.norm_coe]; norm_num)
  subst j
  have c : (u : ℂ) = 1 := by
    apply mul_right_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
    simpa only [face_main,one_mul] using h i
  refine Prod.ext rfl (s3_eq ?_ ?_)
  · simpa only [face_first,c,one_mul] using (h (i+1)).symm
  · simpa only [face_second,c,one_mul] using (h (i+2)).symm

theorem normalize_face (v : Frame) (i : Fin 3) (h : ‖v.val i‖ = 2) :
    ∃ w : Frame, q w = q v ∧ w.val i = 2 := by
  have ha : ‖conj (v.val i) / 2‖ = 1 := by rw [norm_div,Complex.norm_conj,h]; norm_num
  let u : Circle := ⟨conj (v.val i) / 2,mem_sphere_zero_iff_norm.mpr ha⟩
  refine ⟨phase u v,(qeq _ _).mpr ⟨u,rfl⟩,?_⟩
  change conj (v.val i) / 2 * v.val i = 2
  rw [div_mul_eq_mul_div,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  norm_num

theorem face_range (v : Frame) (i : Fin 3) : q v ∈ Set.range (face i) ↔ ‖v.val i‖ = 2 := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨u,hu⟩ := (qeq v (faceRep i x)).mp hx.symm
    have e : (u : ℂ) * faceVec i x i = v.val i := congrFun (congrArg Subtype.val hu) i
    rw [← e,face_main,norm_mul,u.norm_coe]; norm_num
  · intro h
    obtain ⟨w,hw,e⟩ := normalize_face v i h
    have s := ((frame_iff _).mp w.prop).2
    rw [Fin.sum_univ_three] at s
    have a : ‖w.val i‖ ^ 2 = 4 := by rw [e]; norm_num
    have b : ‖w.val (i+1)‖ ^ 2 + ‖w.val (i+2)‖ ^ 2 = 1 := by
      fin_cases i
      · change ‖w.val 0‖ ^ 2 = 4 at a
        change ‖w.val 1‖ ^ 2 + ‖w.val 2‖ ^ 2 = 1
        linarith
      · change ‖w.val 1‖ ^ 2 = 4 at a
        change ‖w.val 2‖ ^ 2 + ‖w.val 0‖ ^ 2 = 1
        linarith
      · change ‖w.val 2‖ ^ 2 = 4 at a
        change ‖w.val 0‖ ^ 2 + ‖w.val 1‖ ^ 2 = 1
        linarith
    let x : S3 := ⟨!₂[w.val (i+1),w.val (i+2)],(Puncture.sphere_iff _).mpr b⟩
    have he : faceRep i x = w := by
      apply Subtype.ext
      funext j
      change faceVec i x j = _
      have t : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> decide
      rcases t with rfl | rfl | rfl
      · exact (face_main _ _).trans e.symm
      · exact face_first i x
      · exact face_second i x
    exact ⟨x,(congrArg q he).trans hw⟩

theorem face_seams_range (v : Frame) : q v ∈ Set.range (seams face) ↔
    ∃ i : Fin 3, ‖v.val i‖ = 2 := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x.1,(face_range v x.1).mp ⟨x.2,hx⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨x,hx⟩ := (face_range v i).mpr hi
    exact ⟨(i,x),hx⟩

end FreePlug
