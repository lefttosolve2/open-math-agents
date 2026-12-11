import SixRankCatalogue
import AxisAssembly
namespace TriLower

abbrev RowCatalogCertificate {n : ℕ} (P : CompatibleRows n) (i : Fin 3) : Prop :=
  ∃ (d : ℕ) (W A : Fin n→ℤ),0<d ∧
    AxisRow.mk d (List.ofFn W) (List.ofFn A)∈axisCatalog n ∧
    (∀ v,(d:ℤ)*P.w v=(P.D:ℤ)*W v) ∧
    (∀ v,(d:ℤ)*(P.row i).height ((P.row i).tail v)=(P.D:ℤ)*A v)

private def lowRows := (axisCatalog 14).filter (fun x=>decide (x.base.toFinset.card≤5))

set_option maxRecDepth 10000 in
private theorem lowRow_checks : lowRows.all (fun x=>
    lowRows.all (fun y=> !axisRatKeyEq x y || (x==y)) &&
    (List.range 14).all (fun v=>decide (x.width.getD v 0+2*x.base.getD v 0≠x.denom)) &&
    decide ((x.width.filter (fun v=>decide (v<0 ∧ -v∈x.width))).length≤5))=true := by
  decide +kernel

private theorem lowRow_mem (P : CompatibleRows 14) (i : Fin 3) (low : (P.row i).r≤4)
    {d : ℕ} {W A : Fin 14→ℤ} (mem : AxisRow.mk d (List.ofFn W) (List.ofFn A)∈axisCatalog 14)
    (ca : ∀ v,(d:ℤ)*(P.row i).height ((P.row i).tail v)=(P.D:ℤ)*A v) :
    AxisRow.mk d (List.ofFn W) (List.ofFn A)∈lowRows := by
  have c := base_count_le (P.row i) P.positive ca
  exact List.mem_filter.mpr ⟨mem,decide_eq_true (by change (List.ofFn A).toFinset.card≤5; omega)⟩

private theorem lowRow_match {x y : AxisRow} (hx : x∈lowRows) (hy : y∈lowRows)
    (matchKey : axisRatKeyEq x y=true) : x=y := by
  have h := List.all_eq_true.mp lowRow_checks x hx
  simp only [Bool.and_eq_true] at h
  simpa only [matchKey,Bool.not_true,Bool.false_or,beq_iff_eq] using List.all_eq_true.mp h.1.1 y hy

private theorem source_sum (f : Fin 3→ℤ) {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∑ l,f l = f i+f j+f k := by
  have enum : ({i,j,k}:Finset (Fin 3))=Finset.univ := Finset.eq_univ_of_card _ (by simp [ij,ik,jk])
  rw [←enum,Finset.sum_insert (by simp [ij,ik]),Finset.sum_pair jk]
  ring

private theorem rowAt {n : ℕ} (a : Fin n→ℤ) (v : ℕ) (hv : v<n) :
    (List.ofFn a).getD v 0=a ⟨v,hv⟩ := by simp [List.getD,hv]

private theorem countedWidth {n : ℕ} (W : Fin n → ℤ) (q : ℤ → Prop) [DecidablePred q] :
    ((List.ofFn W).filter (fun u => decide (q u))).length=(Finset.univ.filter (fun v=>q (W v))).card := by
  have h := (List.nodup_finRange n).card_eq_countP (P:=fun v=>q (W v))
  rw [List.countP_eq_length_filter,List.toFinset_finRange] at h
  rw [List.ofFn_eq_map,List.filter_map,List.length_map]
  exact h.symm

/-- Two axes with at most four interior levels must have the same catalog row.
That row leaves no tile at height zero on the third axis. -/
theorem two_low_rank14_impossible (P : CompatibleRows 14) (i j : Fin 3) (ij : i≠j)
    (li : (P.row i).r≤4) (lj : (P.row j).r≤4)
    (ri : RowCatalogCertificate P i) (rj : RowCatalogCertificate P j) : False := by
  obtain ⟨d,W,A,_,cat,cw,ca⟩ := ri
  obtain ⟨e,V,B,_,cat',cv,cb⟩ := rj
  let x := AxisRow.mk d (List.ofFn W) (List.ofFn A)
  let y := AxisRow.mk e (List.ofFn V) (List.ofFn B)
  have hx : x∈lowRows := lowRow_mem P i li cat ca
  have hy : y∈lowRows := lowRow_mem P j lj cat' cb
  have pD : (P.D:ℤ)≠0 := by exact_mod_cast P.positive.ne'
  have key : axisRatKeyEq x y=true := by
    simp only [x,y,axisRatKeyEq,List.map_ofFn,beq_iff_eq]
    apply congrArg List.ofFn
    funext v
    apply mul_left_cancel₀ pD
    change (P.D:ℤ)*(W v*e)=(P.D:ℤ)*(V v*d)
    calc
      _ = ((d:ℤ)*P.w v)*e := by rw [cw]; ring
      _ = ((e:ℤ)*P.w v)*d := by ring
      _ = _ := by rw [cv]; ring
  have eq := lowRow_match hx hy key
  have den : d=e := congrArg AxisRow.denom eq
  have ab : A=B := List.ofFn_inj.mp (congrArg AxisRow.base eq)
  subst e B
  obtain ⟨k,ik,jk⟩ : ∃ k : Fin 3,i≠k ∧ j≠k := by fin_cases i <;> fin_cases j <;> decide
  let R := P.row k
  obtain ⟨v,hv⟩ := (R.incidence R.source).resolve_left (R.endpoints_ne P.positive)
  have at0 : (P.row k).height ((P.row k).tail v)=0 := hv ▸ R.atSource
  have tile := P.tile v
  rw [source_sum _ ij ik jk,at0] at tile
  have z : P.w v + (P.row i).height ((P.row i).tail v) + (P.row j).height ((P.row j).tail v)=P.D := by omega
  have mul := congrArg (fun a : ℤ=>(d:ℤ)*a) z
  simp only [mul_add,cw,ca,cb] at mul
  have bad : W v + 2*A v = (d:ℤ) := by
    apply mul_left_cancel₀ pD
    linarith only [mul,Int.mul_comm (d:ℤ) (P.D:ℤ),mul_add (P.D:ℤ) (W v) (2*A v),show (P.D:ℤ)*(2*A v)=2*((P.D:ℤ)*A v) by ring]
  have check := List.all_eq_true.mp lowRow_checks x hx
  simp only [Bool.and_eq_true] at check
  have test := List.all_eq_true.mp check.1.2 v.val (List.mem_range.mpr v.isLt)
  exact (show W v+2*A v ≠ d by simpa only [x,rowAt _ _ v.isLt,decide_eq_true_eq] using test) bad

/-- A low axis allows at most five negative tiles that share an absolute width
with another tile. -/
theorem one_low_rank14_paired_negative_le_five (P : CompatibleRows 14) (i : Fin 3)
    (li : (P.row i).r≤4) (ri : RowCatalogCertificate P i) :
    (Finset.univ.filter (fun v=>P.w v<0 ∧ ∃ u,P.w u= -P.w v)).card ≤ 5 := by
  classical
  obtain ⟨d,W,A,pd,cat,cw,ca⟩ := ri
  let x := AxisRow.mk d (List.ofFn W) (List.ofFn A)
  have hx : x∈lowRows := lowRow_mem P i li cat ca
  have pD : 0<(P.D:ℤ) := by exact_mod_cast P.positive
  have pd' : 0<(d:ℤ) := by exact_mod_cast pd
  have inc (v) (h : P.w v<0 ∧ ∃ u,P.w u= -P.w v) :
      W v<0 ∧ -W v∈List.ofFn W := by
    obtain ⟨neg,u,eq⟩ := h
    refine ⟨(mul_lt_mul_iff_right₀ pD).mp ?_,List.mem_ofFn.mpr ⟨u,?_⟩⟩
    · rw [mul_zero,←cw]
      exact mul_neg_of_pos_of_neg pd' neg
    · apply mul_left_cancel₀ pD.ne'
      rw [mul_neg,←cw,←cw,eq,mul_neg]
  have sub := Finset.card_le_card (show
    Finset.univ.filter (fun v=>P.w v<0 ∧ ∃ u,P.w u= -P.w v) ⊆
    Finset.univ.filter (fun v=>W v<0 ∧ -W v∈List.ofFn W) from fun v hv=>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,inc v (Finset.mem_filter.mp hv).2⟩)
  have checks := List.all_eq_true.mp lowRow_checks x hx
  simp only [Bool.and_eq_true,decide_eq_true_eq] at checks
  have list := checks.2
  change ((List.ofFn W).filter (fun v=>decide (v<0 ∧ -v∈List.ofFn W))).length≤5 at list
  rw [countedWidth W (fun z=>z<0 ∧ -z∈List.ofFn W)] at list
  exact sub.trans list
end TriLower
