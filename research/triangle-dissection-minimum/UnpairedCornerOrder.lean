import NineteenTileSixfold
import TwoUnmatchedCorners

open Fig8 TriLower.LatticeTable
namespace TriLower.TwoUnmatched

/-- The tile occurs in no geometric match along a full shared side. -/
def Unpaired {n : ℕ} (T : Fin n → Tile) (i : Fin n) : Prop :=
  ∀ e ∈ FullMatch.touchingPairs T, i ≠ e.1 ∧ i ≠ e.2

private theorem partner_corners (g : Axes) (q : Tile) :
    ∃ r s : Fin 3, r ≠ s ∧ JunctionRay.corner q r = JunctionRay.corner (partner g q) s := by
  rcases q with ⟨a,b,d⟩
  cases g with
  | xy => exact ⟨1,2,by decide,by simp [partner,JunctionRay.corner]⟩
  | xw => exact ⟨1,0,by decide,by simp [partner,JunctionRay.corner]⟩
  | yw => exact ⟨2,0,by decide,by simp [partner,JunctionRay.corner]⟩

theorem FullPairing.touching {n : ℕ} {T : Fin n → Tile} {a b : Fin n} {ι : Type*}
    (P : FullPairing T a b ι) (j : ι) : (P.up j,P.down j) ∈ FullMatch.touchingPairs T := by
  apply FullMatch.mem_touchingPairs.mpr
  refine ⟨FullMatch.mem_pairs.mpr ⟨P.positive j,?_⟩,?_⟩
  · rw [P.down_width]; simp
  · change ∃ r s : Fin 3, r≠s ∧ JunctionRay.corner (T (P.up j)) r = JunctionRay.corner (T (P.down j)) s
    rw [P.paired]
    exact partner_corners _ _

/-- An integral board with exactly two unpaired tiles, one of which misses every
outer corner, needs at least 38 tiles. -/
theorem thirty_eight_le_of_noncorner {n D : ℕ} {T : Fin n → Tile}
    (C : CertifiedTable D T) (two : 2*(FullMatch.touchingPairs T).card+2=n)
    {i : Fin n} (alone : Unpaired T i) (misses : ¬TouchesOuterCorner D (T i)) : 38≤n := by
  obtain ⟨a,b,ne,_,_,total,⟨P⟩⟩ := matching_complement C two
  by_contra small
  have few : Fintype.card ↥(FullMatch.touchingPairs T)<18 := by rw [Fintype.card_coe]; omega
  obtain ⟨ca,cb⟩ := P.outer_corners_of_lt_eighteen C ne total few
  rcases P.exhaustive i with rfl|rfl|⟨j,eq|eq⟩
  · exact misses ca
  · exact misses cb
  · exact (alone _ (P.touching j)).1 eq
  · exact (alone _ (P.touching j)).2 eq

end TriLower.TwoUnmatched
