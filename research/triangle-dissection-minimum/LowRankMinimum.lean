import LowPhysicalRows
import TwoLowRank14
import TriangleLowerComplete
import VerifyRowTree
import Checked12R2
import Checked12R3
import Checked12R4
import Checked12R5
import Checked13R2
import Checked13R3
import Checked13R4
import Checked13R5
import Checked14R2
import Checked14R3
import Checked14R4
open OMA.S_oeis_a290653
namespace TriLower

private theorem low_catalog_cert {n : ℕ} (P : CompatibleRows n) (i : Fin 3)
    (range : n=12 ∨ n=13 ∨ n=14 ∧ (P.row i).r≤4) : RowCatalogCertificate P i := by
  let R := P.row i
  obtain ⟨inside,hRows,admitted⟩ := R.admits_rows P.positive
  have lo := R.two_interior P.positive
  have size := R.bounds_card P.positive
  have cert : ∃ q,axisCertOK n R.r (inferredSource R.r inside :: (inside++[[]])) q=true := by
    rcases range with eq|eq|⟨eq,low⟩
    · subst n
      refine ⟨_,rowTest_sound (lookup:=rowHeights12) admitted ?_⟩
      rcases (show R.r=2 ∨ R.r=3 ∨ R.r=4 ∨ R.r=5 by omega) with e|e|e|e
      · rw [e]; exact check_12_2
      · rw [e]; exact check_12_3
      · rw [e]; exact check_12_4
      · rw [e]; exact check_12_5
    · subst n
      refine ⟨_,rowTest_sound (lookup:=rowHeights13) admitted ?_⟩
      rcases (show R.r=2 ∨ R.r=3 ∨ R.r=4 ∨ R.r=5 by omega) with e|e|e|e
      · rw [e]; exact check_13_2
      · rw [e]; exact check_13_3
      · rw [e]; exact check_13_4
      · rw [e]; exact check_13_5
    · subst n
      refine ⟨_,rowTest_sound (lookup:=rowHeights14) admitted ?_⟩
      change R.r≤4 at low
      rcases (show R.r=2 ∨ R.r=3 ∨ R.r=4 by omega) with e|e|e
      · rw [e]; exact check_14_2
      · rw [e]; exact check_14_3
      · rw [e]; exact check_14_4
  obtain ⟨q,hq⟩ := cert
  exact R.catalog_of_cert P.positive P.w.strictMono P.posCount P.negCount q (hRows ▸ hq)

theorem not_fourteen_physical (perfect : HasPerfectDissection 14) : False := by
  classical
  obtain ⟨P,count⟩ := compatible_rows_with_match_count perfect
  let W := Finset.univ.filter (fun v=>P.w v<0 ∧ ∃ u,P.w u= -P.w v)
  let U := Finset.univ.filter (fun v=>0<P.w v)
  have dis : Disjoint W U := by
    apply Finset.disjoint_left.mpr
    intro v hw hu
    exact (Finset.mem_filter.mp hw).2.1.not_gt (Finset.mem_filter.mp hu).2
  have Wcap : W.card≤7 := by
    have h := Finset.card_le_univ (W∪U)
    rw [Finset.card_union_of_disjoint dis,Fintype.card_fin] at h
    have p : 7≤U.card := P.posCount
    omega
  obtain ⟨i,li⟩ : ∃ i,(P.row i).r≤4 := by
    by_contra! high
    have h : 3*(Finset.univ : Finset (Fin 3)).card≤W.card := count _ (fun k _=>high k)
    simp only [Finset.card_univ,Fintype.card_fin] at h
    omega
  have ri := low_catalog_cert P i (.inr (.inr ⟨rfl,li⟩))
  have Wfive : W.card≤5 := one_low_rank14_paired_negative_le_five P i li ri
  obtain ⟨j,ij,lj⟩ : ∃ j, i≠j ∧ (P.row j).r≤4 := by
    by_contra! only
    let S := Finset.univ.erase i
    have h : 3*S.card≤W.card := count S (fun k hk=>only k (Ne.symm (Finset.mem_erase.mp hk).1))
    have c : S.card=2 := by simp [S]
    omega
  exact two_low_rank14_impossible P i j ij li lj ri (low_catalog_cert P j (.inr (.inr ⟨rfl,lj⟩)))

theorem fifteen_le_physical {n : ℕ} (two : 2≤n) (perfect : HasPerfectDissection n) : 15≤n := by
  have twelve := twelve_le_of_dissection two perfect
  by_contra! small
  rcases (show n=12 ∨ n=13 ∨ n=14 by omega) with h|h|h
  · obtain ⟨P⟩ := compatible_rows_of_perfect two perfect
    exact no_compatible_catalog (.inl h) P (fun i=>low_catalog_cert P i (.inl h))
  · obtain ⟨P⟩ := compatible_rows_of_perfect two perfect
    exact no_compatible_catalog (.inr (.inl h)) P (fun i=>low_catalog_cert P i (.inr (.inl h)))
  · subst n
    exact not_fourteen_physical perfect

#print axioms fifteen_le_physical

end TriLower
