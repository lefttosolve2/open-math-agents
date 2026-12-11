import OMAStatements.S_mo_309940

namespace OMA.S_mo_309940

/-! ### Part 1: Any rational constant `c = p / q < 1/5` forces `C(6)` -/

private lemma part1 (S : Type) (R : List (List (S × Bool))) (Λ p q : ℕ)
    (hΛ : 0 < Λ) (_hq : 0 < q) (hpq : 5 * p < q)
    (hgirth : ∀ r ∈ R, Λ ≤ r.length)
    (hpiece : ∀ x : List (S × Bool), IsPiece R x → q * x.length ≤ p * Λ) :
    (∀ r ∈ R, ∀ x : List (S × Bool), IsPiece R x → 5 * x.length < r.length) ∧
    (∀ r ∈ R, ∀ ps : List (List (S × Bool)),
      (∀ x ∈ ps, IsPiece R x) → ps.flatten = r → 6 ≤ ps.length) := by
  have h5 : ∀ r ∈ R, ∀ x : List (S × Bool), IsPiece R x → 5 * x.length < r.length := by
    intro r hr x hx
    have h1 : q * x.length ≤ p * Λ := hpiece x hx
    have h2 : Λ ≤ r.length := hgirth r hr
    have hmul : q * (5 * x.length) < q * r.length := by
      have ha : q * (5 * x.length) = 5 * (q * x.length) := by
        rw [← Nat.mul_assoc, Nat.mul_comm q 5, Nat.mul_assoc]
      have hb : 5 * (q * x.length) ≤ 5 * (p * Λ) := Nat.mul_le_mul_left 5 h1
      have hc : 5 * (p * Λ) = (5 * p) * Λ := (Nat.mul_assoc 5 p Λ).symm
      have hd : (5 * p) * Λ < q * Λ := Nat.mul_lt_mul_of_pos_right hpq hΛ
      have he : q * Λ ≤ q * r.length := Nat.mul_le_mul_left q h2
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  refine ⟨h5, ?_⟩
  intro r hr ps hps hflat
  have hbound : ∀ (ls : List (List (S × Bool))),
      (∀ x ∈ ls, 5 * x.length < r.length) →
      (ls = [] ∧ ls.flatten.length = 0) ∨ 5 * ls.flatten.length < ls.length * r.length := by
    intro ls
    induction ls with
    | nil =>
      intro _
      left
      exact ⟨rfl, rfl⟩
    | cons x tl ih =>
      intro hall
      right
      have hx : 5 * x.length < r.length := hall x (by simp)
      have htl := ih (fun y hy => hall y (by simp [hy]))
      rw [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.add_mul,
        Nat.one_mul]
      rcases htl with ⟨rfl, h0⟩ | hlt
      · simp at h0 ⊢; omega
      · omega
  have hps5 : ∀ x ∈ ps, 5 * x.length < r.length := fun x hx => h5 r hr x (hps x hx)
  rcases hbound ps hps5 with ⟨rfl, h0⟩ | hlt
  · have : Λ ≤ r.length := hgirth r hr
    rw [← hflat] at this
    simp at this
    omega
  · rw [hflat] at hlt
    by_contra hle
    have hps_le : ps.length ≤ 5 := by omega
    have hle_mul : ps.length * r.length ≤ 5 * r.length := Nat.mul_le_mul_right r.length hps_le
    omega

/-! ### Part 2: Euler's formula / combinatorial Gauss–Bonnet obstruction -/

private lemma part2 (ι : Type) (F : Finset ι) (V E : ℕ) (deg : ι → ℕ)
    (heuler : (V : ℤ) - (E : ℤ) + (F.card : ℤ) = 2)
    (hdegV : 3 * V ≤ 2 * E)
    (hdegF : ∑ f ∈ F, deg f = 2 * E) :
    (12 : ℤ) ≤ ∑ f ∈ F, ((6 : ℤ) - (deg f : ℤ)) ∧
    ∃ f ∈ F, deg f ≤ 5 := by
  have hnsmul : ∀ (n : ℕ), n • (6 : ℤ) = 6 * (n : ℤ) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => rw [succ_nsmul, ih]; omega
  have hsum : ∑ f ∈ F, ((6 : ℤ) - (deg f : ℤ)) = 6 * (F.card : ℤ) - 2 * (E : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hnsmul]
    have hcast : ∑ f ∈ F, (deg f : ℤ) = (2 * E : ℕ) := by
      have hsum_cast : ∀ t : Finset ι, ∑ f ∈ t, (deg f : ℤ) = ((∑ f ∈ t, deg f : ℕ) : ℤ) := by
        intro t
        induction t using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ih, Int.natCast_add]
      rw [hsum_cast F, hdegF]
    rw [hcast]
    omega
  have hge12 : (12 : ℤ) ≤ ∑ f ∈ F, ((6 : ℤ) - (deg f : ℤ)) := by
    rw [hsum]
    omega
  refine ⟨hge12, ?_⟩
  by_contra hno
  have hall : ∀ f ∈ F, 6 ≤ deg f := by
    intro f hf
    by_contra hlt
    exact hno ⟨f, hf, by omega⟩
  have hle0 : ∑ f ∈ F, ((6 : ℤ) - (deg f : ℤ)) ≤ 0 :=
    Finset.sum_induction (fun f => (6 : ℤ) - (deg f : ℤ)) (fun x => x ≤ 0)
      (fun _ _ ha hb => by omega) (by omega) (fun f hf => by have := hall f hf; omega)
  omega

/-! ### Part 3: Sharpness at `c = 1/5` via the dodecahedron presentation -/

private lemma dodecaRelators_len : dodecaRelators.length = 12 := rfl

private lemma dodeca_mem_iff (r : List (Fin 30 × Bool)) :
    r ∈ dodecaRelators ↔ ∃ i : Fin 12, r = dodecaRelators[i.val]'(by
      rw [dodecaRelators_len]; exact i.isLt) := by
  constructor
  · intro hr
    rcases List.getElem_of_mem hr with ⟨n, hn, rfl⟩
    exact ⟨⟨n, by rw [← dodecaRelators_len]; exact hn⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact List.getElem_mem _

private lemma dodeca_get_len (i : Fin 12) :
    (dodecaRelators[i.val]'(by rw [dodecaRelators_len]; exact i.isLt)).length = 5 := by
  revert i; decide

private lemma dodeca_get_nodup_fst (i : Fin 12) :
    ((dodecaRelators[i.val]'(by rw [dodecaRelators_len]; exact i.isLt)).map Prod.fst).Nodup := by
  revert i; decide

private lemma dodeca_get_cyc_red (i : Fin 12) :
    let r := dodecaRelators[i.val]'(by rw [dodecaRelators_len]; exact i.isLt)
    (∀ j : Fin 4, r[j.val]'(by rw [dodeca_get_len]; omega) ≠
      invLetter (r[j.val + 1]'(by rw [dodeca_get_len]; omega))) ∧
    r[4]'(by rw [dodeca_get_len]; omega) ≠
      invLetter (r[0]'(by rw [dodeca_get_len]; omega)) := by
  revert i; decide

private lemma dodeca_inter_le_one (i j : Fin 12) (hij : i ≠ j) :
    let ri := (dodecaRelators[i.val]'(by rw [dodecaRelators_len]; exact i.isLt)).map Prod.fst
    let rj := (dodecaRelators[j.val]'(by rw [dodecaRelators_len]; exact j.isLt)).map Prod.fst
    (ri.filter (fun e => decide (e ∈ rj))).length ≤ 1 := by
  revert i j; decide

private lemma not_proper_power_of_len5_nodup {α : Type*} (r : List α)
    (hlen : r.length = 5) (hnodup : r.Nodup) : ¬ IsProperPower r := by
  rintro ⟨u, k, hk2, heq⟩
  have hsum_rep : ∀ (m a : ℕ), (List.replicate m a).sum = m * a := by
    intro m a
    induction m with
    | zero => simp
    | succ m ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]
  have hmul : 5 = k * u.length := by
    have := congrArg List.length heq
    rw [hlen, List.length_flatten, List.map_replicate, hsum_rep] at this
    exact this
  have hu1 : u.length = 1 ∧ k = 5 := by
    have hle5 : k ≤ 5 := by
      cases hu : u.length with
      | zero => rw [hu, Nat.mul_zero] at hmul; omega
      | succ m =>
        have hpos : 0 < m + 1 := Nat.succ_pos m
        have hle : k ≤ k * (m + 1) := Nat.le_mul_of_pos_right k hpos
        rw [← hu, ← hmul] at hle
        exact hle
    have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl <;> omega
  rcases hu1 with ⟨hu1, rfl⟩
  rcases List.length_eq_one_iff.mp hu1 with ⟨a, rfl⟩
  rw [heq] at hnodup
  simp at hnodup

private lemma mem_map_fst_invWord {S : Type*} (r : List (S × Bool)) (e : S) :
    e ∈ (invWord r).map Prod.fst ↔ e ∈ r.map Prod.fst := by
  unfold invWord invLetter
  simp

private lemma nodup_fst_invWord {S : Type*} (r : List (S × Bool))
    (h : (r.map Prod.fst).Nodup) : ((invWord r).map Prod.fst).Nodup := by
  unfold invWord invLetter
  have heq : ((r.reverse.map (fun l => (l.1, !l.2))).map Prod.fst) = (r.map Prod.fst).reverse := by
    rw [List.map_map, List.map_reverse]
    rfl
  rw [heq]
  exact List.nodup_reverse.mpr h

private lemma invWord_len {S : Type*} (r : List (S × Bool)) : (invWord r).length = r.length := by
  unfold invWord
  simp

private lemma cyclicShift_len {α : Type*} (w : List α) (k : ℕ) :
    (cyclicShift w k).length = w.length := by
  unfold cyclicShift
  rw [List.length_append, List.length_drop, List.length_take]
  by_cases hw : w.length = 0
  · simp [hw]
  · have hlt : k % w.length < w.length := Nat.mod_lt k (Nat.pos_of_ne_zero hw)
    omega

private lemma mem_cyclicShift {α : Type*} (w : List α) (k : ℕ) (a : α) :
    a ∈ cyclicShift w k ↔ a ∈ w := by
  unfold cyclicShift
  rw [List.mem_append]
  constructor
  · intro h
    rcases h with h | h
    · exact List.mem_of_mem_drop h
    · exact List.mem_of_mem_take h
  · intro h
    have hsplit : w = w.take (k % w.length) ++ w.drop (k % w.length) :=
      (List.take_append_drop (k % w.length) w).symm
    rw [hsplit, List.mem_append] at h
    exact h.symm

private lemma cyclicShift_get_last {α : Type*} (w : List α) (hw : w.length = 5) (k : ℕ)
    (hk : k < 5) :
    (cyclicShift w k)[4]'(by rw [cyclicShift_len, hw]; omega) =
      w[(k + 4) % 5]'(by rw [hw]; exact Nat.mod_lt _ (by omega)) := by
  unfold cyclicShift
  have hmod : k % w.length = k := by rw [hw]; exact Nat.mod_eq_of_lt hk
  simp only [hmod]
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · have hdrop : (w.drop k).length = 5 - k := by rw [List.length_drop, hw]
    have hge : (w.drop k).length ≤ 4 := by omega
    rw [List.getElem_append_right hge]
    rw [List.getElem_take]
    congr 1
    omega

private lemma nodup_of_map_fst_nodup {S : Type*} (r : List (S × Bool))
    (h : (r.map Prod.fst).Nodup) : r.Nodup :=
  List.Nodup.of_map Prod.fst h

private lemma not_mem_both_and_inv {S : Type*} (r : List (S × Bool))
    (h : (r.map Prod.fst).Nodup) (a : S × Bool) :
    ¬ (a ∈ r ∧ a ∈ invWord r) := by
  rintro ⟨h1, h2⟩
  unfold invWord invLetter at h2
  rw [List.mem_map] at h2
  rcases h2 with ⟨b, hb, hab⟩
  have hb' : b ∈ r := List.mem_reverse.mp hb
  have hfst : b.1 = a.1 := by simpa using congrArg Prod.fst hab
  have hsnd : (!b.2) = a.2 := by simpa using congrArg Prod.snd hab
  have hne : b ≠ a := by
    intro heq
    rw [heq] at hsnd
    cases a.2 <;> simp at hsnd
  rcases List.getElem_of_mem h1 with ⟨i, hi, rfl⟩
  rcases List.getElem_of_mem hb' with ⟨j, hj, rfl⟩
  have hij : i ≠ j := by
    intro h0; subst h0; exact hne rfl
  have hget : (r.map Prod.fst)[j]'(by simp [hj]) = (r.map Prod.fst)[i]'(by simp [hi]) := by
    simp [hfst]
  have hfn := List.nodup_iff_injective_getElem.mp h
  have heq_idx := @hfn ⟨j, by simp [hj]⟩ ⟨i, by simp [hi]⟩ hget
  exact hij (by simpa using (congrArg Fin.val heq_idx).symm)

private lemma symmetrized_dodeca_decomp (w : List (Fin 30 × Bool))
    (hw : w ∈ symmetrized dodecaRelators) :
    ∃ (i : Fin 12) (inv : Bool) (k : Fin 5),
      let r := dodecaRelators[i.val]'(by rw [dodecaRelators_len]; exact i.isLt)
      w = cyclicShift (if inv then invWord r else r) k.val := by
  unfold symmetrized at hw
  rw [List.mem_flatMap] at hw
  rcases hw with ⟨base, hbase, hshift⟩
  rw [List.mem_map] at hshift
  rcases hshift with ⟨k, hk, rfl⟩
  rw [List.mem_range] at hk
  rw [List.mem_append] at hbase
  rcases hbase with hpos | hneg
  · rw [dodeca_mem_iff] at hpos
    rcases hpos with ⟨i, rfl⟩
    have hk5 : k < 5 := by rwa [dodeca_get_len i] at hk
    exact ⟨i, false, ⟨k, hk5⟩, rfl⟩
  · rw [List.mem_map] at hneg
    rcases hneg with ⟨r, hr, rfl⟩
    rw [dodeca_mem_iff] at hr
    rcases hr with ⟨i, rfl⟩
    have hk5 : k < 5 := by rwa [invWord_len, dodeca_get_len i] at hk
    exact ⟨i, true, ⟨k, hk5⟩, rfl⟩

private lemma nodup_filter_ge_two {α : Type*} [DecidableEq α] (l₁ l₂ : List α)
    (hn : l₁.Nodup) {a b : α} (hab : a ≠ b)
    (ha₁ : a ∈ l₁) (hb₁ : b ∈ l₁) (ha₂ : a ∈ l₂) (hb₂ : b ∈ l₂) :
    2 ≤ (l₁.filter (fun e => decide (e ∈ l₂))).length := by
  set fl := l₁.filter (fun e => decide (e ∈ l₂))
  have hfl_nd : fl.Nodup := hn.filter _
  have ha : a ∈ fl := List.mem_filter.mpr ⟨ha₁, decide_eq_true ha₂⟩
  have hb : b ∈ fl := List.mem_filter.mpr ⟨hb₁, decide_eq_true hb₂⟩
  cases hfl : fl with
  | nil => rw [hfl] at ha; simp at ha
  | cons x tl =>
    cases htl : tl with
    | nil =>
      rw [hfl, htl] at ha hb
      simp at ha hb
      exact absurd (ha.trans hb.symm) hab
    | cons y rest =>
      simp

private lemma dodeca_piece_le_one (x : List (Fin 30 × Bool))
    (hx : IsPiece dodecaRelators x) : x.length ≤ 1 := by
  by_contra hgt
  have hx2 : 2 ≤ x.length := by omega
  rcases hx with ⟨w₁, w₂, hw₁, hw₂, hne, hsuf₁, hsuf₂⟩
  rcases symmetrized_dodeca_decomp w₁ hw₁ with ⟨i₁, inv₁, k₁, rfl⟩
  rcases symmetrized_dodeca_decomp w₂ hw₂ with ⟨i₂, inv₂, k₂, rfl⟩
  set r₁ := dodecaRelators[i₁.val]'(by rw [dodecaRelators_len]; exact i₁.isLt)
  set r₂ := dodecaRelators[i₂.val]'(by rw [dodecaRelators_len]; exact i₂.isLt)
  set b₁ := if inv₁ then invWord r₁ else r₁
  set b₂ := if inv₂ then invWord r₂ else r₂
  have hb₁_len : b₁.length = 5 := by
    dsimp only [b₁]; split_ifs
    · rw [invWord_len]; exact dodeca_get_len i₁
    · exact dodeca_get_len i₁
  have hb₂_len : b₂.length = 5 := by
    dsimp only [b₂]; split_ifs
    · rw [invWord_len]; exact dodeca_get_len i₂
    · exact dodeca_get_len i₂
  have hb₁_nd : (b₁.map Prod.fst).Nodup := by
    dsimp only [b₁]
    split_ifs
    · exact nodup_fst_invWord r₁ (dodeca_get_nodup_fst i₁)
    · exact dodeca_get_nodup_fst i₁
  -- Extract the last two elements of x
  let a : Fin 30 × Bool := x[x.length - 2]'(by omega)
  let c : Fin 30 × Bool := x[x.length - 1]'(by omega)
  have ha_x : a ∈ x := List.getElem_mem _
  have hc_x : c ∈ x := List.getElem_mem _
  -- Since x is a suffix of cyclicShift b₁ k₁ and cyclicShift b₂ k₂, both a and c belong to both
  rcases hsuf₁ with ⟨p₁, hp₁⟩
  rcases hsuf₂ with ⟨p₂, hp₂⟩
  have ha_w₁ : a ∈ cyclicShift b₁ k₁.val := by rw [← hp₁]; exact List.mem_append_right _ ha_x
  have hc_w₁ : c ∈ cyclicShift b₁ k₁.val := by rw [← hp₁]; exact List.mem_append_right _ hc_x
  have ha_w₂ : a ∈ cyclicShift b₂ k₂.val := by rw [← hp₂]; exact List.mem_append_right _ ha_x
  have hc_w₂ : c ∈ cyclicShift b₂ k₂.val := by rw [← hp₂]; exact List.mem_append_right _ hc_x
  have ha_b₁ : a ∈ b₁ := (mem_cyclicShift b₁ k₁.val a).mp ha_w₁
  have hc_b₁ : c ∈ b₁ := (mem_cyclicShift b₁ k₁.val c).mp hc_w₁
  have ha_b₂ : a ∈ b₂ := (mem_cyclicShift b₂ k₂.val a).mp ha_w₂
  have hc_b₂ : c ∈ b₂ := (mem_cyclicShift b₂ k₂.val c).mp hc_w₂
  -- Prove a.1 ≠ c.1 using Nodup of (cyclicShift b₁ k₁).map Prod.fst
  have hw₁_nd : ((cyclicShift b₁ k₁.val).map Prod.fst).Nodup := by
    have hperm : (cyclicShift b₁ k₁.val).map Prod.fst =
        (b₁.map Prod.fst).drop (k₁.val % b₁.length) ++
        (b₁.map Prod.fst).take (k₁.val % b₁.length) := by
      unfold cyclicShift
      rw [List.map_append, List.map_drop, List.map_take]
    rw [hperm]
    exact (List.Perm.nodup_iff (by
      have h1 := List.perm_append_comm
        (l₁ := (b₁.map Prod.fst).drop (k₁.val % b₁.length))
        (l₂ := (b₁.map Prod.fst).take (k₁.val % b₁.length))
      rw [List.take_append_drop] at h1
      exact h1)).mpr hb₁_nd
  have hac_fst : a.1 ≠ c.1 := by
    have hlen_w₁ : (p₁ ++ x).length = (cyclicShift b₁ k₁.val).length := congrArg List.length hp₁
    rw [List.length_append] at hlen_w₁
    have ha_idx : (cyclicShift b₁ k₁.val)[p₁.length + (x.length - 2)]'(by omega) = a := by
      simp only [← hp₁, a]
      rw [List.getElem_append_right (by omega)]
      congr 1; omega
    have hc_idx : (cyclicShift b₁ k₁.val)[p₁.length + (x.length - 1)]'(by omega) = c := by
      simp only [← hp₁, c]
      rw [List.getElem_append_right (by omega)]
      congr 1; omega
    intro heq
    have hget : ((cyclicShift b₁ k₁.val).map Prod.fst)[p₁.length + (x.length - 2)]'(by
        simp; omega) =
        ((cyclicShift b₁ k₁.val).map Prod.fst)[p₁.length + (x.length - 1)]'(by
        simp; omega) := by
      simp [ha_idx, hc_idx, heq]
    have hfn := List.nodup_iff_injective_getElem.mp hw₁_nd
    have hidx := congrArg Fin.val (@hfn ⟨p₁.length + (x.length - 2), by simp; omega⟩
      ⟨p₁.length + (x.length - 1), by simp; omega⟩ hget)
    dsimp only at hidx
    omega
  -- Both a.1 and c.1 lie in r₁.map Prod.fst and r₂.map Prod.fst, forcing i₁ = i₂
  have ha_r₁ : a.1 ∈ r₁.map Prod.fst := by
    have h : a.1 ∈ b₁.map Prod.fst := List.mem_map_of_mem ha_b₁
    dsimp only [b₁] at h
    split_ifs at h
    · exact (mem_map_fst_invWord r₁ a.1).mp h
    · exact h
  have hc_r₁ : c.1 ∈ r₁.map Prod.fst := by
    have h : c.1 ∈ b₁.map Prod.fst := List.mem_map_of_mem hc_b₁
    dsimp only [b₁] at h
    split_ifs at h
    · exact (mem_map_fst_invWord r₁ c.1).mp h
    · exact h
  have ha_r₂ : a.1 ∈ r₂.map Prod.fst := by
    have h : a.1 ∈ b₂.map Prod.fst := List.mem_map_of_mem ha_b₂
    dsimp only [b₂] at h
    split_ifs at h
    · exact (mem_map_fst_invWord r₂ a.1).mp h
    · exact h
  have hc_r₂ : c.1 ∈ r₂.map Prod.fst := by
    have h : c.1 ∈ b₂.map Prod.fst := List.mem_map_of_mem hc_b₂
    dsimp only [b₂] at h
    split_ifs at h
    · exact (mem_map_fst_invWord r₂ c.1).mp h
    · exact h
  have hi_eq : i₁ = i₂ := by
    by_contra hij
    have hle1 := dodeca_inter_le_one i₁ i₂ hij
    have hge2 := nodup_filter_ge_two (r₁.map Prod.fst) (r₂.map Prod.fst)
      (dodeca_get_nodup_fst i₁) hac_fst ha_r₁ hc_r₁ ha_r₂ hc_r₂
    dsimp only [r₁, r₂] at hge2
    omega
  subst hi_eq
  -- Now r₁ = r₂; prove inv₁ = inv₂
  have hinv_eq : inv₁ = inv₂ := by
    cases inv₁ <;> cases inv₂
    · rfl
    · exfalso; exact not_mem_both_and_inv r₁ (dodeca_get_nodup_fst i₁) a ⟨ha_b₁, ha_b₂⟩
    · exfalso; exact not_mem_both_and_inv r₁ (dodeca_get_nodup_fst i₁) a ⟨ha_b₂, ha_b₁⟩
    · rfl
  subst hinv_eq
  -- Now b₁ = b₂; compare the last element (index 4) of cyclicShift b₁ k₁ and cyclicShift b₁ k₂
  have hlast₁ : (cyclicShift b₁ k₁.val)[4]'(by rw [cyclicShift_len, hb₁_len]; omega) = c := by
    have hlen1 : p₁.length + x.length = 5 := by
      have := congrArg List.length hp₁
      rw [List.length_append, cyclicShift_len, hb₁_len] at this
      exact this
    simp only [← hp₁, c]
    rw [List.getElem_append_right (by omega)]
    congr 1; omega
  have hp₂' : p₂ ++ x = cyclicShift b₁ k₂.val := hp₂
  have hlast₂ : (cyclicShift b₁ k₂.val)[4]'(by rw [cyclicShift_len, hb₁_len]; omega) = c := by
    have hlen2 : p₂.length + x.length = 5 := by
      have := congrArg List.length hp₂'
      rw [List.length_append, cyclicShift_len, hb₁_len] at this
      exact this
    simp only [← hp₂', c]
    rw [List.getElem_append_right (by omega)]
    congr 1; omega
  rw [cyclicShift_get_last b₁ hb₁_len k₁.val k₁.isLt] at hlast₁
  rw [cyclicShift_get_last b₁ hb₁_len k₂.val k₂.isLt] at hlast₂
  have heq_last : b₁[(k₁.val + 4) % 5]'(by rw [hb₁_len]; exact Nat.mod_lt _ (by omega)) =
      b₁[(k₂.val + 4) % 5]'(by rw [hb₁_len]; exact Nat.mod_lt _ (by omega)) :=
    hlast₁.trans hlast₂.symm
  have hfn := List.nodup_iff_injective_getElem.mp (nodup_of_map_fst_nodup b₁ hb₁_nd)
  have hidx_eq := congrArg Fin.val (@hfn
    ⟨(k₁.val + 4) % 5, by rw [hb₁_len]; exact Nat.mod_lt _ (by omega)⟩
    ⟨(k₂.val + 4) % 5, by rw [hb₁_len]; exact Nat.mod_lt _ (by omega)⟩ heq_last)
  dsimp only at hidx_eq
  have hk_eq : k₁ = k₂ := by
    apply Fin.ext
    have h1 := k₁.isLt
    have h2 := k₂.isLt
    omega
  subst hk_eq
  exact hne rfl

private lemma dodeca_piece_exists :
    ∃ x : List (Fin 30 × Bool), IsPiece dodecaRelators x ∧ x.length = 1 := by
  refine ⟨[(0, true)], ?_, rfl⟩
  let r₀ := dodecaRelators[0]'(by rw [dodecaRelators_len]; omega)
  let r₁ := dodecaRelators[1]'(by rw [dodecaRelators_len]; omega)
  refine ⟨cyclicShift r₀ 1, cyclicShift (invWord r₁) 0, ?_, ?_, ?_, ?_, ?_⟩
  · unfold symmetrized
    rw [List.mem_flatMap]
    refine ⟨r₀, List.mem_append_left _ (List.getElem_mem _), ?_⟩
    rw [List.mem_map]
    exact ⟨1, List.mem_range.mpr (by decide), rfl⟩
  · unfold symmetrized
    rw [List.mem_flatMap]
    refine ⟨invWord r₁, List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem _)), ?_⟩
    rw [List.mem_map]
    exact ⟨0, List.mem_range.mpr (by decide), rfl⟩
  · decide
  · refine ⟨[(3, true), (5, true), (7, true), (1, false)], by decide⟩
  · refine ⟨[(4, true), (12, true), (10, false), (2, false)], by decide⟩

private lemma dodeca_boundary_zero :
    cellularBoundary₂ dodecaRelators (fun _ => 1) = fun _ => 0 := by
  funext e
  revert e
  decide

private lemma dodeca_closed_cycles_get (i : Fin 12) :
    let r := dodecaRelators[i.val]'(by rw [dodecaRelators_len]; exact i.isLt)
    ∀ j : Fin 5,
      (directedEndpoints (r[j.val]'(by rw [dodeca_get_len]; exact j.isLt))).2 =
      (directedEndpoints (r[(j.val + 1) % 5]'(by rw [dodeca_get_len]; exact Nat.mod_lt _ (by omega)))).1 := by
  revert i; decide

private lemma part3 :
    dodecaRelators.length = 12 ∧
    (∀ r ∈ dodecaRelators, r.length = 5 ∧ IsCyclicallyReduced r ∧ ¬ IsProperPower r) ∧
    (∀ x : List (Fin 30 × Bool), IsPiece dodecaRelators x → 5 * x.length ≤ 5) ∧
    (∃ x : List (Fin 30 × Bool), IsPiece dodecaRelators x ∧ x.length = 1) ∧
    (cellularBoundary₂ dodecaRelators (fun _ => 1) = fun _ => 0) ∧
    (∀ r ∈ dodecaRelators, IsClosedDodecaCycle r) := by
  refine ⟨dodecaRelators_len, ?_, ?_, dodeca_piece_exists, dodeca_boundary_zero, ?_⟩
  · intro r hr
    rw [dodeca_mem_iff] at hr
    rcases hr with ⟨i, rfl⟩
    have hlen := dodeca_get_len i
    have hnd := nodup_of_map_fst_nodup _ (dodeca_get_nodup_fst i)
    have hcr := dodeca_get_cyc_red i
    refine ⟨hlen, ⟨?_, ?_⟩, not_proper_power_of_len5_nodup _ hlen hnd⟩
    · intro j hj
      exact hcr.1 ⟨j, by omega⟩
    · intro _
      simpa [hlen] using hcr.2
  · intro x hx
    have := dodeca_piece_le_one x hx
    omega
  · intro r hr
    rw [dodeca_mem_iff] at hr
    rcases hr with ⟨i, rfl⟩
    have hlen := dodeca_get_len i
    refine ⟨by omega, ?_⟩
    intro j hj
    have h := dodeca_closed_cycles_get i ⟨j, by omega⟩
    simpa [hlen] using h

end OMA.S_mo_309940

open OMA.S_mo_309940 in
theorem OMA.solution : type_of% @OMA.S_mo_309940.main :=
  ⟨part1, part2, part3⟩
