-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
module

public import ChiralBand.Joint.ShuffleBase

@[expose] public section

/-! The six increasing lattice paths in a two-by-two grid. A name w01222
records the values of its map on the ordered vertices. -/
noncomputable section
namespace Chiral.Shuffle
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Simplicial
open CapHomology CapHomology.Mesh.Universal AW Relative LocalForm
variable {X : Type} [TopologicalSpace X]

def w0122 : ⦋3⦌ ⟶ ⦋2⦌ := SimplexCategory.σ 2
def w0001 : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 1 ≫ SimplexCategory.σ 0
def w0112 : ⦋3⦌ ⟶ ⦋2⦌ := SimplexCategory.σ 1
def w0011 : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 2 ≫ SimplexCategory.σ 0
def w0012 : ⦋3⦌ ⟶ ⦋2⦌ := SimplexCategory.σ 0
def w0111 : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 2 ≫ SimplexCategory.σ 1
def w01222 : ⦋4⦌ ⟶ ⦋2⦌ := SimplexCategory.σ 3 ≫ SimplexCategory.σ 2
def w01122 : ⦋4⦌ ⟶ ⦋2⦌ := SimplexCategory.σ 3 ≫ SimplexCategory.σ 1
def w01112 : ⦋4⦌ ⟶ ⦋2⦌ := SimplexCategory.σ 2 ≫ SimplexCategory.σ 1
def w00122 : ⦋4⦌ ⟶ ⦋2⦌ := SimplexCategory.σ 3 ≫ SimplexCategory.σ 0
def w00112 : ⦋4⦌ ⟶ ⦋2⦌ := SimplexCategory.σ 2 ≫ SimplexCategory.σ 0
def w00012 : ⦋4⦌ ⟶ ⦋2⦌ := SimplexCategory.σ 1 ≫ SimplexCategory.σ 0

def tile {n : ℕ} (x y : S X n) : Q ⟶ (K (X × X)).X n := gen (join x y)

def square (x : S X 2) (y : S X 2) : Q ⟶ (K (X × X)).X 4 :=
  tile (pre w01222 x) (pre w00012 y)
  - tile (pre w01122 x) (pre w00112 y)
  + tile (pre w01112 x) (pre w00122 y)
  + tile (pre w00122 x) (pre w01112 y)
  - tile (pre w00112 x) (pre w01122 y)
  + tile (pre w00012 x) (pre w01222 y)

def right (x : S X 2) (y : S X 1) : Q ⟶ (K (X × X)).X 3 :=
  tile (pre w0122 x) (pre w0001 y)
  - tile (pre w0112 x) (pre w0011 y)
  + tile (pre w0012 x) (pre w0111 y)

def left (x : S X 1) (y : S X 2) : Q ⟶ (K (X × X)).X 3 :=
  tile (pre w0111 x) (pre w0012 y)
  - tile (pre w0011 x) (pre w0112 y)
  + tile (pre w0001 x) (pre w0122 y)

theorem tile_d (x y : S X 4) :
    tile x y ≫ (K (X × X)).d 4 3 =
      tile (face 0 x) (face 0 y) - tile (face 1 x) (face 1 y) +
      tile (face 2 x) (face 2 y) - tile (face 3 x) (face 3 y) +
      tile (face 4 x) (face 4 y) := by
  exact gen_d4 (join x y)

end Chiral.Shuffle
