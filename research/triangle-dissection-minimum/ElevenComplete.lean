import StrictSeven
import NormalizeSealedSeven
import SealedSplitSevenEnd
import TwoInteriorComplete
import SevenUprightsRequired
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem twelve_le_of_dissection {n : ℕ} (hn : 2≤n) (d : HasPerfectDissection n) : 12≤n := by
  classical
  obtain ⟨b,side,T,f,t,shape,cov,dis,per,corn,unique,L,hL,sides⟩ := dissection_corners_equilateral hn d
  have seven := seven_uprights_required b t f T side shape cov dis per corn unique hL sides
  have four := four_inverted_required b t f T side shape cov dis per corn unique hL sides
  have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => Nonempty (UpTriangle b (T i)))
  simp only [Finset.card_univ,Fintype.card_fin] at total
  rw [Fintype.card_subtype] at four
  apply Nat.le_of_not_gt
  intro lt
  have up : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card=7 := by omega
  have dn : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=4 := by rw [Fintype.card_subtype]; omega
  by_cases h : ∀ i j,i≠j → t i+t j<1
  · exact strict_seven_upright_four_inverted b t f T side shape cov dis per corn unique hL sides h up dn
  obtain ⟨inj,small,pair⟩ := corner_scales b T f t dis per corn
  have cs (l) := And.intro (corn l).1 (And.intro (small l) (corn l).2.2)
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  obtain ⟨i,j,k,ij,ik,jk,sat,ba,gik,gjk⟩ := ordered_filled_side inj pair h
  rcases normalized_sealed_seven b t f T side shape cov dis per corn unique hL sides ij ik jk gik gjk sat ba up with two|one|one
  · exact sealed_two_interior_four_down_impossible b t f T side shape cov dis per corn ij ik jk ba (by linarith) sat two.some dn
  · exact sealed_seven_one_interior_impossible shape cov dis per cs res ij ik jk inj sat gik gjk one.some dn
  · exact sealed_seven_one_interior_impossible shape cov dis per cs res ij.symm jk ik inj (by linarith) gjk gik one.some dn

end TriLower
