import OMAStatements.S_mo_485389

namespace OMA.P_mo_485389

open OMA.S_mo_485389

private def gen : List ℕ → Option (ℕ × List ℕ)
  | [] => some (1, [])
  | k :: ks => (gen ks).bind (prepend k)

private lemma correction_cons (k : ℕ) (ks : List ℕ) :
    correction (k :: ks) = 3 ^ ks.length + 2 ^ k * correction ks := by
  unfold correction
  rw [List.length_cons, Nat.add_sub_cancel, Finset.sum_range_succ']
  simp only [List.take_zero, List.sum_nil, pow_zero, Nat.sub_zero, one_mul,
    List.take_succ_cons, List.sum_cons, pow_add, Finset.mul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : ks.length - (i + 1) = ks.length - 1 - i := by omega
  rw [hsub, mul_assoc]

private lemma gen_formula :
    ∀ (ks : List ℕ) (x : ℕ) (xs : List ℕ),
      gen ks = some (x, xs) → 3 ^ ks.length * x + correction ks = 2 ^ ks.sum
  | [], x, xs, h => by
    simp [gen, correction] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    norm_num
  | k :: ks, x, xs, h => by
    simp only [gen, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨y, ys⟩, hy, hp⟩
    have ih := gen_formula ks y ys hy
    simp only [prepend] at hp
    split_ifs at hp with hcond
    · obtain ⟨hm3, _, _⟩ := hcond
      cases hp
      have hx : 3 * ((2 ^ k * y - 1) / 3) + 1 = 2 ^ k * y := by omega
      rw [List.length_cons, correction_cons, List.sum_cons]
      calc
        3 ^ (ks.length + 1) * ((2 ^ k * y - 1) / 3) +
            (3 ^ ks.length + 2 ^ k * correction ks)
            = 3 ^ ks.length * (3 * ((2 ^ k * y - 1) / 3) + 1) +
              2 ^ k * correction ks := by ring
        _ = 2 ^ k * (3 ^ ks.length * y + correction ks) := by rw [hx]; ring
        _ = 2 ^ k * 2 ^ ks.sum := by rw [ih]
        _ = 2 ^ (k + ks.sum) := (pow_add 2 k ks.sum).symm

private lemma oddPath_of_gen :
    ∀ (ks : List ℕ) (x : ℕ) (xs : List ℕ),
      gen ks = some (x, xs) → OddPath ks.length x xs
  | [], x, xs, h => by
    simp [gen] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | k :: ks, x, xs, h => by
    simp only [gen, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨y, ys⟩, hy, hp⟩
    have ih := oddPath_of_gen ks y ys hy
    simp only [prepend] at hp
    split_ifs at hp with hcond
    · obtain ⟨_, hx1, hx2⟩ := hcond
      cases hp
      refine ⟨hx1, Nat.odd_iff.mpr hx2, ⟨k, ?_⟩, ih⟩
      omega

private lemma gen_of_oddPath :
    ∀ (n x : ℕ) (xs : List ℕ),
      OddPath n x xs → ∃ ks : List ℕ, ks.length = n ∧ gen ks = some (x, xs)
  | 0, x, [], h => by
    have hx : x = 1 := h
    subst hx
    exact ⟨[], rfl, rfl⟩
  | 0, _, _ :: _, h => by cases h
  | _ + 1, _, [], h => by cases h
  | n + 1, x, y :: ys, h => by
    rcases h with ⟨hx1, hxodd, ⟨k, hk⟩, htail⟩
    obtain ⟨ks, hlen, hgen⟩ := gen_of_oddPath n y ys htail
    refine ⟨k :: ks, by simp [hlen], ?_⟩
    simp only [gen, hgen, Option.bind_some, prepend]
    have hx2 : x % 2 = 1 := Nat.odd_iff.mp hxodd
    have hm3 : (2 ^ k * y) % 3 = 1 := by omega
    have hdiv : (2 ^ k * y - 1) / 3 = x := by omega
    rw [if_pos ⟨hm3, by omega, by omega⟩]
    simp [hdiv]

end OMA.P_mo_485389

theorem OMA.solution : type_of% @OMA.S_mo_485389.main :=
  ⟨OMA.P_mo_485389.gen, rfl, fun _ _ => rfl,
    OMA.P_mo_485389.gen_formula,
    fun n x xs =>
      ⟨OMA.P_mo_485389.gen_of_oddPath n x xs,
       fun ⟨ks, hlen, hgen⟩ => hlen ▸ OMA.P_mo_485389.oddPath_of_gen ks x xs hgen⟩⟩
