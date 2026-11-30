import A24Moves
import A24Envelope
import A24Inventory

/-! The product pruning test bounds every realization of a search state. -/
namespace Erdos1052.Fifth73.Search
open Finset

private theorem prod_list (xs : List ℕ) (h : xs.Nodup) (f : ℕ → ℚ) :
    (xs.map f).prod = xs.toFinset.prod f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp h
    simp [absent,ih rest]

private theorem residual_ratio {n s R} (c : Case n) (h : Remainder n s R) :
    (R.prod fun p => ratio (powerAt n p)) = (s.num:ℚ)/s.den := by
  have pos (p) (hp : p ∈ R) : 0<powerAt n p := Nat.pow_pos (remaining_spec c (h.subset hp)).1.pos
  have den0 : (s.den:ℚ) ≠ 0 := by exact_mod_cast h.residual.2.1.ne'
  have prod0 : ((R.prod (powerAt n) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Finset.prod_pos pos).ne'
  calc
    _ = ((R.prod (fun p => powerAt n p + 1) : ℕ) : ℚ) / (R.prod (powerAt n) : ℕ) := by
      push_cast
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have nz : (powerAt n p : ℚ) ≠ 0 := by exact_mod_cast (pos p hp).ne'
      unfold ratio
      field_simp
    _ = _ := by
      apply (div_eq_div_iff prod0 den0).mpr
      exact_mod_cast (by simpa [mul_comm] using h.residual.2.2.symm :
        (R.prod (fun p => powerAt n p+1))*s.den = s.num*R.prod (powerAt n))

theorem pruning_preserves {n s d R} (c : Case n) (h : Remainder n s R) (inv : Inventory n d s R) :
    (s.num:ℚ)/s.den ≤ pivotEnvelope s (owed d s) (s.slots-(owed d s).length)
      (largeLeft d s (owed d s)) := by
  let must := owed d s
  let M := must.toFinset
  let free := s.slots - must.length
  let large := largeLeft d s must
  let opts := optionalSmall s must
  let S := opts.toFinset
  let a := pivotFloor s must free large
  let fv := fun p => ratio (powerAt n p)
  let upper := fun p => ratio (leastPower s p)
  have Msub : M ⊆ R := by
    intro p hp
    have mem := List.mem_filter.mp (List.mem_toFinset.mp hp)
    have key : p ∈ d.mandatory ++ s.supplied.map Prod.fst := by simpa using mem.1
    have info := (List.mem_append.mp key).elim (inv.mandatory p) (inv.supplied p)
    by_contra notIn
    exact (inv.coverage p info.1 info.2 notIn).2 (by simpa using mem.2)
  obtain ⟨H,Hsub,cardH⟩ := Finset.exists_subset_card_eq (unseen_large_count inv)
  let U := (R \ M) \ H
  have Hrest : H ⊆ R \ M := Finset.Subset.trans Hsub (Finset.filter_subset _ _)
  have Urest : U ⊆ R \ M := Finset.sdiff_subset
  have uR : U ⊆ R := Urest.trans Finset.sdiff_subset
  have optNodup : opts.Nodup := List.Nodup.filter _ (by decide : ([17,29,37,41,53,61,73,89,97,101] : List ℕ).Nodup)
  have cardM : M.card=must.length := List.toFinset_card_of_nodup (owed_nodup d s)
  have cardU : U.card=free-large := by
    rw [Finset.card_sdiff_of_subset Hrest,Finset.card_sdiff_of_subset Msub,h.residual.1,cardM,cardH]
  have baseline : a ≤ tailFloor s := by
    dsimp [a,pivotFloor]; split_ifs
    · exact le_trans (by decide : 1 ≤ 102^2) (le_max_right _ _)
    · exact max_le (le_trans (by decide : 1 ≤ 102^2) (le_max_right _ _)) (min_le_left _ _)
  have pv : 0 < a := by dsimp [a,pivotFloor]; split_ifs <;> omega
  have known (p) (hp : p ∈ R) : fv p ≤ upper p := by
    have prime := (remaining_spec c (h.subset hp)).1
    exact term_anti (Nat.pow_pos prime.pos) (Nat.pow_le_pow_right prime.pos (actual_lower_exp c h hp))
  have square (p) (hp : p ∈ R) : p^2 ≤ powerAt n p := by
    obtain ⟨prime,⟨k,hk⟩,_,_⟩ := remaining_spec c (h.subset hp)
    have pos := factor_positive (Finset.mem_sdiff.mp (h.subset hp)).1
    exact Nat.pow_le_pow_right prime.pos (by omega)
  have big (p) (hp : p ∈ H) : fv p ≤ ratio (largeFloor s) := by
    obtain ⟨rest,privateBase⟩ := Finset.mem_filter.mp (Hsub hp)
    have rp := (Finset.mem_sdiff.mp rest).1
    have info : 1000000<p ∧ p ∉ labels := by simpa [largeBase] using privateBase
    have ge : 1000001 ≤ p := info.1
    exact term_anti (by dsimp [largeFloor]; omega)
      (max_le (h.previous p rp) ((Nat.pow_le_pow_left ge 2).trans (square p rp)))
  have tail (p) (hp : p ∈ U) (out : p ∉ S) : fv p ≤ ratio a := by
    have rp := uR hp
    obtain ⟨prime,_,mod4,ge⟩ := remaining_spec c (h.subset rp)
    have notMust : p ∉ must := fun hm => (Finset.mem_sdiff.mp (Urest hp)).2 (List.mem_toFinset.mpr hm)
    have above : 102 ≤ p := by
      by_contra! lt
      have list := (by decide : ∀ j : Fin 102, j.val.Prime → 17 ≤ j.val → j.val%4=1 →
        j.val ∈ ([17,29,37,41,53,61,73,89,97,101] : List ℕ)) ⟨p,lt⟩ prime ge mod4
      exact out (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨list,by simp [inv.available p rp,notMust]⟩))
    exact term_anti pv (baseline.trans (max_le (h.previous p rp)
      ((Nat.pow_le_pow_left above 2).trans (square p rp))))
  have bound := three_part_product_bound M H U S fv upper (ratio (largeFloor s)) (ratio a)
    (lt_of_lt_of_le zero_lt_one (term_one_le _)) (fun p => zero_le_one.trans (term_one_le _))
    (fun p hp => known p (Msub hp)) big (fun p hp _ => known p (uR hp)) tail
  have p1 := Finset.prod_sdiff (f:=fv) Msub
  have p2 := Finset.prod_sdiff (f:=fv) Hrest
  rw [← residual_ratio c h]
  change R.prod fv ≤ _
  rw [← p1,← p2]
  change U.prod fv * H.prod fv * M.prod fv ≤
    (must.map upper).prod * ratio (largeFloor s)^large *
    (ratio a^(free-large) * (opts.map (fun p => max 1 (upper p / ratio a))).prod)
  rw [prod_list must (owed_nodup d s),prod_list opts optNodup]
  rw [cardH,cardU] at bound
  simpa only [mul_comm,mul_assoc,mul_left_comm] using bound

end Erdos1052.Fifth73.Search
