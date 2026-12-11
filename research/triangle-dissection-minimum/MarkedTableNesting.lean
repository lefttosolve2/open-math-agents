import SizedSlotRefinement
import MarkedDissection

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower

private theorem marked_x_le {n k : ℕ} (B : MarkedTable n k) (i : Fin k) : (B.points i).1 ≤ B.scale := by
  obtain ⟨J,hit⟩ := B.six i
  let q := B.tiles (J 0)
  have h : Bounded B.scale q := B.valid.bounded _
  have v : atVertex q (B.points i).1 (B.points i).2 := hit 0
  have l := min_le_left (0:ℤ) q.d
  have m := le_max_right (0:ℤ) q.d
  have t := le_max_left (0:ℤ) q.d
  unfold Bounded at h
  rcases v with v|v|v <;> omega

/-- Replacing a smallest upright tile preserves both sets of marks if the
first coordinate of every outer mark lies beyond the slot's horizontal span. -/
theorem MarkedTable.nest {m n h k c : ℕ} (O : MarkedTable (m+1) h) (B : MarkedTable n k)
    (p : Fin (m+1)) (posC : 0<c) (width : (O.tiles p).d=c) (minimal : ∀ i,c ≤ (O.tiles i).d.natAbs)
    (outside : ∀ i, (O.points i).1<(O.tiles p).a ∨ (O.tiles p).a+c<(O.points i).1) :
    Nonempty (MarkedTable (m+n) (h+k)) := by
  classical
  let V := B.scale
  let a := (O.tiles p).a
  let b := (O.tiles p).b
  let inn (j : Fin n) := tileScale c (B.tiles j)
  let table := unitPatch V O.tiles p inn
  have vpos : (0:ℤ)<V := by exact_mod_cast B.pos
  have cpos : (0:ℤ)<c := by exact_mod_cast posC
  have slotPos : 0≤a := by
    have hh := (O.valid.bounded p).1
    dsimp [a]
    rw [width,min_eq_left (Int.natCast_nonneg c),add_zero] at hh
    exact hh
  have smaller (j : Fin n) : (inn j).d.natAbs<V*c := by
    simpa [inn,V,tileScale,Int.natAbs_mul,Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left (B.small j) posC
  have cv : c<O.scale := by simpa [width] using O.small p
  have cert : CertifiedTable (O.scale*V) table := CertifiedTable.sizedPatch O.valid (B.valid.scaled posC)
    width B.pos minimal smaller
  let f (i : Fin h) : ℤ × ℤ := (V*(O.points i).1,V*(O.points i).2)
  let g (j : Fin k) : ℤ × ℤ := (V*a+c*(B.points j).1,V*b+c*(B.points j).2)
  have fi : Function.Injective f := by
    intro i j eq
    apply O.points.injective
    exact Prod.ext (mul_left_cancel₀ vpos.ne' (congrArg Prod.fst eq))
      (mul_left_cancel₀ vpos.ne' (congrArg Prod.snd eq))
  have gi : Function.Injective g := by
    intro i j eq
    apply B.points.injective
    exact Prod.ext (mul_left_cancel₀ cpos.ne' (add_left_cancel (congrArg Prod.fst eq)))
      (mul_left_cancel₀ cpos.ne' (add_left_cancel (congrArg Prod.snd eq)))
  have avoid (i : Fin h) (j : Fin k) : f i≠g j := by
    intro same
    have eq := congrArg Prod.fst same
    change (V:ℤ)*(O.points i).1=V*a+c*(B.points j).1 at eq
    rcases outside i with left|right
    · have low := mul_lt_mul_of_pos_left left vpos
      have non := mul_nonneg cpos.le (B.nonnegative j)
      change (V:ℤ)*(O.points i).1<V*a at low
      omega
    · have high := mul_lt_mul_of_pos_left right vpos
      change (V:ℤ)*(a+c)<V*(O.points i).1 at high
      have leq := mul_le_mul_of_nonneg_left (marked_x_le B j) cpos.le
      change (c:ℤ)*(B.points j).1≤c*(V:ℤ) at leq
      rw [mul_add,mul_comm (V:ℤ) (c:ℤ)] at high
      omega
  let P : Fin (h+k) ↪ ℤ × ℤ := ⟨Fin.append f g,Fin.append_injective_iff.mpr ⟨fi,gi,avoid⟩⟩
  refine ⟨⟨_,Nat.mul_pos O.pos B.pos,table,cert,?_,P,?_,?_⟩⟩
  · rw [Fin.forall_fin_add]
    constructor
    · intro i
      simpa [table,tileScale,Int.natAbs_mul,Nat.mul_comm] using
        Nat.mul_lt_mul_of_pos_right (O.small (p.succAbove i)) B.pos
    · intro j
      change (unitPatch V O.tiles p inn (Fin.natAdd m j)).d.natAbs < O.scale*V
      rw [unitPatch_inner]
      exact (smaller j).trans_le (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left V cv.le)
  · rw [Fin.forall_fin_add]
    constructor
    · intro i
      simpa [P,f] using mul_nonneg vpos.le (O.nonnegative i)
    · intro i
      simpa [P,g] using add_nonneg (mul_nonneg vpos.le slotPos) (mul_nonneg cpos.le (B.nonnegative i))
  · rw [Fin.forall_fin_add]
    constructor
    · intro i
      obtain ⟨J,hit⟩ := O.six i
      have retained (j : Fin 6) : J j ≠ p := by
        intro eq
        have v := hit j
        rw [eq] at v
        have limits := outside i
        unfold atVertex at v
        omega
      choose z hz using fun j => Fin.exists_succAbove_eq (retained j)
      let K : Fin 6 ↪ Fin m := ⟨z, fun u v eq => J.injective ((hz u).symm.trans ((congrArg p.succAbove eq).trans (hz v)))⟩
      refine ⟨K.trans (Fin.castAddEmb n),?_⟩
      intro j
      change atVertex (unitPatch V O.tiles p inn (Fin.castAdd n (z j)))
        ((Fin.append f g) (Fin.castAdd k i)).1 ((Fin.append f g) (Fin.castAdd k i)).2
      rw [unitPatch_outer,Fin.append_left,hz]
      exact atVertex_scale V (hit j)
    · intro i
      obtain ⟨J,hit⟩ := B.six i
      refine ⟨J.trans (Fin.natAddEmb m),?_⟩
      intro j
      change atVertex (unitPatch V O.tiles p inn (Fin.natAdd m (J j)))
        ((Fin.append f g) (Fin.natAdd h i)).1 ((Fin.append f g) (Fin.natAdd h i)).2
      rw [unitPatch_inner,Fin.append_right]
      exact atVertex_shift _ _ (atVertex_scale c (hit j))

end TriLower
#print axioms TriLower.MarkedTable.nest
