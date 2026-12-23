-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.DetectNoSection

@[expose] public section

/-! A section over the punctured neighbourhood would be a lift of the
projected transverse circle. Once it agrees with the given lift at either
of two opposite points it agrees everywhere, which is impossible. -/
noncomputable section
namespace Pillow
open Set MatchBoundary Transverse

theorem noSection (b : Bool) (N : Set Ball) (ho : IsOpen N) (hw : (middle,foot b) ∈ N)
    (s : C(↥(N ∩ branchᶜ),Solid)) (hs : ∀ v, proj (s v) = v.val) : False := by
  obtain ⟨d,hd,hn⟩ := small b N ho hw
  let a : C(Circle,Solid) := ⟨fun z => contour b (d,z),by fun_prop⟩
  let g : C(Circle,↥(N ∩ branchᶜ)) :=
    ⟨fun z => ⟨proj (a z),hn z,regular b d hd z⟩,by fun_prop⟩
  have he (z : Circle) : proj (s (g z)) = proj (a z) := hs _
  have op (z : Circle) : a (-z) = flip (a z) := opposite b d z
  have eq (z : Circle) : g (-z) = g z := Subtype.ext (by
    change proj (a (-z)) = proj (a z)
    rw [op,proj_flip])
  have start : ∃ z, s (g z) = a z := by
    rcases (proj_eq _ _).mp (he 1) with h|h
    · exact ⟨1,h⟩
    · exact ⟨-1,by rw [eq,h,op]⟩
  obtain ⟨z,hz⟩ := start
  let A : C(Circle,↥(proj ⁻¹' branchᶜ)) :=
    ⟨fun w => ⟨a w,regular b d hd w⟩,a.continuous.subtype_mk _⟩
  let S : C(Circle,↥(proj ⁻¹' branchᶜ)) :=
    ⟨fun w => ⟨s (g w),show proj (s (g w)) ∉ branch by rw [he]; exact regular b d hd w⟩,
      (s.continuous.comp g.continuous).subtype_mk _⟩
  have e := double.sheets.eq_of_comp_eq S.continuous A.continuous
    (funext fun w => Subtype.ext (he w)) z (Subtype.ext hz)
  have h : s (g (-z)) = a (-z) := congrArg Subtype.val (congrFun e (-z))
  rw [eq,hz,op] at h
  exact regular b d hd z ((branch_iff (a z)).mpr h)

end Pillow
