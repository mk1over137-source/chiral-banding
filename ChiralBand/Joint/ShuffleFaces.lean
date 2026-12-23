-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShufflePaths

@[expose] public section

/-! The alternating boundary of the six paths. Faces along the
interior diagonals cancel. The exterior faces give the two prisms. -/
noncomputable section
namespace Chiral.Shuffle
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal AW Relative LocalForm
variable {X : Type} [TopologicalSpace X]

theorem cut01222 (x : S X 2) (i : Fin 5) :
    face i (pre w01222 x) =
    ![pre w0111 (face 0 x),
      pre w0111 (face 1 x),
      pre w0122 x,
      pre w0122 x,
      pre w0122 x] i := by
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk,Matrix.cons_val,face_pre,pre_face] <;>
    apply congrArg (fun f => pre f x) <;> ext j <;> fin_cases j <;> rfl

theorem cut01122 (x : S X 2) (i : Fin 5) :
    face i (pre w01122 x) =
    ![pre w0011 (face 0 x),
      pre w0122 x,
      pre w0122 x,
      pre w0112 x,
      pre w0112 x] i := by
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk,Matrix.cons_val,face_pre,pre_face] <;>
    apply congrArg (fun f => pre f x) <;> ext j <;> fin_cases j <;> rfl

theorem cut01112 (x : S X 2) (i : Fin 5) :
    face i (pre w01112 x) =
    ![pre w0001 (face 0 x),
      pre w0112 x,
      pre w0112 x,
      pre w0112 x,
      pre w0111 (face 2 x)] i := by
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk,Matrix.cons_val,face_pre,pre_face] <;>
    apply congrArg (fun f => pre f x) <;> ext j <;> fin_cases j <;> rfl

theorem cut00122 (x : S X 2) (i : Fin 5) :
    face i (pre w00122 x) =
    ![pre w0122 x,
      pre w0122 x,
      pre w0011 (face 1 x),
      pre w0012 x,
      pre w0012 x] i := by
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk,Matrix.cons_val,face_pre,pre_face] <;>
    apply congrArg (fun f => pre f x) <;> ext j <;> fin_cases j <;> rfl

theorem cut00112 (x : S X 2) (i : Fin 5) :
    face i (pre w00112 x) =
    ![pre w0112 x,
      pre w0112 x,
      pre w0012 x,
      pre w0012 x,
      pre w0011 (face 2 x)] i := by
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk,Matrix.cons_val,face_pre,pre_face] <;>
    apply congrArg (fun f => pre f x) <;> ext j <;> fin_cases j <;> rfl

theorem cut00012 (x : S X 2) (i : Fin 5) :
    face i (pre w00012 x) =
    ![pre w0012 x,
      pre w0012 x,
      pre w0012 x,
      pre w0001 (face 1 x),
      pre w0001 (face 2 x)] i := by
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk,Matrix.cons_val,face_pre,pre_face] <;>
    apply congrArg (fun f => pre f x) <;> ext j <;> fin_cases j <;> rfl

theorem square_d (x y : S X 2) :
    square x y ≫ (K (X × X)).d 4 3 =
      (left (face 0 x) y - left (face 1 x) y + left (face 2 x) y) +
      (right x (face 0 y) - right x (face 1 y) + right x (face 2 y)) := by
  simp only [square,Preadditive.add_comp,Preadditive.sub_comp,tile_d]
  simp only [cut01222,cut01122,cut01112,cut00122,cut00112,cut00012,
    Matrix.cons_val,left,right]
  abel

end Chiral.Shuffle
