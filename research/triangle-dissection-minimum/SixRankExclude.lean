import SixRankGeometry
import SixRankCatalogue
import AxisAssembly
namespace TriLower

private theorem unmatched_count (w : Fin 14 → ℤ) (l : List ℤ) :
    ((List.ofFn w).filter (fun u=>decide (-u∉l))).length=
      (Finset.univ.filter (fun v=> -w v∉l)).card := by
  have h := (List.nodup_finRange 14).card_eq_countP (P:=fun i=> -w i∉l)
  rw [List.countP_eq_length_filter,List.toFinset_finRange] at h
  rw [List.ofFn_eq_map,List.filter_map,List.length_map]
  exact h.symm

theorem low_rank14_excludes_high (P : CompatibleRows 14) (i j : Fin 3)
    (six : (P.row i).r=6) (low : (P.row j).r≤5)
    (d : ℕ) (W A : Fin 14→ℤ) (_pd : 0<d)
    (cat : AxisRow.mk d (List.ofFn W) (List.ofFn A)∈axisCatalog 14)
    (cw : ∀ v,(d:ℤ)*P.w v=(P.D:ℤ)*W v)
    (ca : ∀ v,(d:ℤ)*(P.row j).height ((P.row j).tail v)=(P.D:ℤ)*A v) : False := by
  have small := base_count_le (P.row j) P.positive ca
  have many := low_row_many_unpaired cat (show (List.ofFn A).toFinset.card ≤ 6 by omega)
  change 2<((List.ofFn W).filter (fun u=>decide (-u∉List.ofFn W))).length at many
  rw [unmatched_count] at many
  have pD : (P.D:ℤ)≠0 := by exact_mod_cast P.positive.ne'
  have tail (v) (nom : -W v ∉ List.ofFn W) : (P.row i).tail v=(P.row i).source := by
    apply ((P.row i).six_unpaired P.positive six P.w.injective v).mp
    rintro ⟨u,he⟩
    apply nom
    refine List.mem_ofFn.mpr ⟨u,?_⟩
    apply mul_left_cancel₀ pD
    rw [mul_neg,←cw,←cw,he,mul_neg]
  have cap := (P.row i).six_two_out P.positive six ((P.row i).endpoints_ne P.positive)
  have inc : Finset.univ.filter (fun v=> -W v∉List.ofFn W) ⊆
      Finset.univ.filter (fun v=>(P.row i).tail v=(P.row i).source) := fun v hv=>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,tail v (Finset.mem_filter.mp hv).2⟩
  have card := Finset.card_le_card inc
  omega

theorem three_rank_six_impossible (P : CompatibleRows 14) (six : ∀ i,(P.row i).r=6) : False := by
  let R := P.row 0
  obtain ⟨v,hv⟩ := (R.incidence R.source).resolve_left (R.endpoints_ne P.positive)
  have unmatched := (R.six_unpaired P.positive (six 0) P.w.injective v).mpr hv
  have atSrc (i) : (P.row i).tail v=(P.row i).source :=
    ((P.row i).six_unpaired P.positive (six i) P.w.injective v).mp unmatched
  have maximal : P.w v=P.D := by simpa only [atSrc,OrderedAxisRow.atSource,Finset.sum_const_zero,add_zero] using P.tile v
  have equiv : R.height (R.head v)=P.D := by
    have e := R.width v
    rw [hv,R.atSource,sub_zero] at e
    exact e.trans maximal
  have last := R.height.injective (equiv.trans R.atSink.symm)
  have src := (R.sink_from_top P.positive R.source).mp ((R.mem_outs _ _).mpr ⟨v,hv,last⟩)
  rw [R.source_zero] at src
  have sixR : R.r=6 := six 0
  simp [sixR] at src

theorem no_fourteen_from_smaller_ranks (P : CompatibleRows 14)
    (rows : ∀ i,(P.row i).r≤5 → ∃ (d : ℕ) (W A : Fin 14→ℤ),0<d ∧
      AxisRow.mk d (List.ofFn W) (List.ofFn A)∈axisCatalog 14 ∧
      (∀ v,(d:ℤ)*P.w v=(P.D:ℤ)*W v) ∧
      (∀ v,(d:ℤ)*(P.row i).height ((P.row i).tail v)=(P.D:ℤ)*A v)) : False := by
  by_cases low : ∀ i,(P.row i).r≤5
  · exact no_compatible_catalog (Or.inr (Or.inr rfl)) P (fun i=>rows i (low i))
  push Not at low
  obtain ⟨i,hi⟩ := low
  have bound (j) := (P.row j).bounds_card P.positive
  have sixI : (P.row i).r=6 := by have := bound i; omega
  by_cases high : ∀ j,(P.row j).r=6
  · exact three_rank_six_impossible P high
  push Not at high
  obtain ⟨j,hj⟩ := high
  have lowJ : (P.row j).r≤5 := by have := bound j; omega
  obtain ⟨d,W,A,pd,cat,cw,ca⟩ := rows j lowJ
  exact low_rank14_excludes_high P i j sixI lowJ d W A pd cat cw ca
end TriLower
