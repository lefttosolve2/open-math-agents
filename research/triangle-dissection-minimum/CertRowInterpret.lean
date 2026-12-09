import CertEdgesInterpret
import CertRowScale
namespace TriLower.OrderedAxisRow
variable {n D : ℕ} {w : Fin n → ℤ}

private theorem length_cells {α : Type*} (f : Fin n → α) (P : α → Prop) [DecidablePred P] :
    ((List.ofFn f).filter (fun x=>decide (P x))).length=(Finset.univ.filter (fun i=>P (f i))).card := by
  have h := (List.nodup_finRange n).card_eq_countP (P:=fun i=>P (f i))
  rw [List.countP_eq_length_filter,List.toFinset_finRange] at h
  rw [List.ofFn_eq_map,List.filter_map,List.length_map]
  exact h.symm

/-- Sound interpretation of an individual enumerated graph certificate. The two
cross-products use the tiling's original scale and the certificate's positive scale. -/
theorem catalog_of_cert (R : OrderedAxisRow D w) (hD : 0<D) (order : StrictMono w)
    (up : 7≤(Finset.univ.filter (fun v=>0<w v)).card)
    (dn : 4≤(Finset.univ.filter (fun v=>w v<0)).card)
    (q : List ℤ) (ok : axisCertOK n R.r R.fullRows q=true) :
    ∃ (d : ℕ) (W A : Fin n → ℤ), 0<d ∧
      AxisRow.mk d (List.ofFn W) (List.ofFn A) ∈ axisCatalog n ∧
      (∀ v,(d:ℤ)*w v=(D:ℤ)*W v) ∧
      (∀ v,(d:ℤ)*R.height (R.tail v)=(D:ℤ)*A v) := by
  simp only [axisCertOK,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    decide_eq_false_iff_not,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨len,start⟩,pos⟩,eq⟩,outcome⟩ := ok
  let d := q[R.r+1]?.getD 0
  let Q (u : Fin (R.r+2)) := q[u.val]?.getD 0
  let W (v : Fin n) := Q (R.head v)-Q (R.tail v)
  let A (v : Fin n) := Q (R.tail v)
  have sc (i) : d*R.height i=(D:ℤ)*Q i := R.list_harmonic_certificate hD q start eq i
  have cw (v) : d*w v=(D:ℤ)*W v := by
    rw [←R.width v,mul_sub,sc,sc,←mul_sub]
  have pD : 0<(D:ℤ) := by exact_mod_cast hD
  have incQ : StrictMono Q := by
    intro i j ij
    apply (mul_lt_mul_iff_right₀ pD).mp
    rw [←sc,←sc]
    exact mul_lt_mul_of_pos_left (R.height.strictMono ij) pos
  have incW : StrictMono W := by
    intro i j ij
    apply (mul_lt_mul_iff_right₀ pD).mp
    rw [←cw,←cw]
    exact mul_lt_mul_of_pos_left (order ij) pos
  have listQ : q=List.ofFn Q := by
    apply List.ext_getElem (by simp only [List.length_ofFn,len])
    intro i hi _
    simp only [List.getElem_ofFn,Q,List.getElem?_eq_getElem hi,Option.getD_some]
  have sorted : q.Pairwise (· < ·) := listQ ▸ List.pairwise_ofFn.mpr incQ
  let pair (v : Fin n) := (W v,A v)
  have edge : sortedCertEdges R.fullRows q=List.ofFn pair := R.sorted_edges_eq q W A (fun _=>rfl) (fun _=>rfl) incW
  rw [edge] at outcome
  have projW : (List.ofFn pair).map Prod.fst=List.ofFn W := List.map_ofFn
  have projA : (List.ofFn pair).map Prod.snd=List.ofFn A := List.map_ofFn
  rw [projW,projA] at outcome
  have nodup := List.nodup_ofFn.mpr incW.injective
  have signP (v) : 0<W v ↔ 0<w v := by
    rw [←mul_pos_iff_of_pos_left pD,←cw,mul_pos_iff_of_pos_left pos]
  have signN (v) : W v<0 ↔ w v<0 := by
    have h : (D:ℤ)*W v<0 ↔ W v<0 := by
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ pD : (D:ℤ)*W v < (D:ℤ)*0 ↔ W v<0)
    have h' : d*w v<0 ↔ w v<0 := by
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ pos : d*w v < d*0 ↔ w v<0)
    rw [←cw] at h
    exact h.symm.trans h'
  have up' : 7≤((List.ofFn pair).filter (fun a=>decide (0<a.1))).length := by
    rw [length_cells pair (fun a=>0<a.1)]
    simpa only [pair,signP] using up
  have dn' : 4≤((List.ofFn pair).filter (fun a=>decide (a.1<0))).length := by
    rw [length_cells pair (fun a=>a.1<0)]
    simpa only [pair,signN] using dn
  have mem : AxisRow.mk d.toNat (List.ofFn W) (List.ofFn A)∈axisCatalog n := by
    apply outcome.resolve_left
    exact not_or.mpr ⟨not_or.mpr ⟨not_or.mpr ⟨not_not_intro sorted,not_not_intro nodup⟩,not_lt_of_ge up'⟩,not_lt_of_ge dn'⟩
  have cd : (d.toNat:ℤ)=d := Int.toNat_of_nonneg pos.le
  refine ⟨d.toNat,W,A,by omega,mem,?_,?_⟩
  · intro v
    rw [cd,cw]
  · intro v
    rw [cd,sc]

end TriLower.OrderedAxisRow
