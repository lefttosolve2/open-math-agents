import OMAStatements.S_mo_360487

namespace OMA.X_mo_360487
open OMA.S_mo_360487 Finset

/-- cyclic offset of `j` from `i`. -/
def cd {d : ℕ} (i j : Fin d) : ℕ := if i.val ≤ j.val then j.val - i.val else j.val + d - i.val

def P {d : ℕ} (i : Fin d) (k : ℕ) : Finset (Fin d) :=
  univ.filter (fun j => 1 ≤ cd i j ∧ cd i j ≤ k)

theorem cd_lt {d : ℕ} (i j : Fin d) : cd i j < d := by
  unfold cd; have := i.2; have := j.2; split_ifs <;> omega

theorem cd_self {d : ℕ} (i : Fin d) : cd i i = 0 := by simp [cd]

theorem card_P {d : ℕ} (i : Fin d) (k : ℕ) (hk : k < d) : (P i k).card = k := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) i.2
  let f : ℕ → Fin d := fun r => ⟨if i.val + 1 + r < d then i.val + 1 + r else
    if i.val + 1 + r - d < d then i.val + 1 + r - d else 0,
    by have := i.2; split_ifs <;> omega⟩
  have : P i k = (range k).image f := by
    ext j
    simp only [P, mem_filter, mem_univ, true_and, mem_image, mem_range, f]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨cd i j - 1, by omega, ?_⟩
      apply Fin.ext
      simp only
      have := i.2; have := j.2
      unfold cd at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> omega
    · rintro ⟨r, hr, rfl⟩
      have hi := i.2
      have hv : (f r).val = if i.val + 1 + r < d then i.val + 1 + r else
          if i.val + 1 + r - d < d then i.val + 1 + r - d else 0 := rfl
      unfold cd
      rw [hv]
      split_ifs <;> omega
  rw [this, card_image_of_injOn, card_range]
  intro a ha b hb hab
  simp only [coe_range, Set.mem_Iio] at ha hb
  have hab' := congrArg Fin.val hab
  simp only [f] at hab'
  have hi := i.2
  split_ifs at hab' <;> omega

theorem notMem_P {d : ℕ} (i : Fin d) (k : ℕ) : i ∉ P i k := by
  simp [P, cd_self]

def blk {d : ℕ} (i : Fin d) (k : ℕ) (e : ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun j => if j = i then ({e} : Finset ℤ) else if j ∈ P i k then {-1, 1} else {0})

theorem mem_blk {d : ℕ} {i : Fin d} {k : ℕ} {e : ℤ} {v : Fin d → ℤ} :
    v ∈ blk i k e ↔ ∀ j, (if j = i then v j = e else if j ∈ P i k then (v j = -1 ∨ v j = 1)
      else v j = 0) := by
  simp only [blk, Fintype.mem_piFinset]
  refine forall_congr' fun j => ?_
  split_ifs <;> simp

theorem card_blk {d : ℕ} (i : Fin d) (k : ℕ) (hk : k < d) (e : ℤ) : (blk i k e).card = 2 ^ k := by
  rw [blk, Fintype.card_piFinset]
  have : ∀ j, (if j = i then ({e} : Finset ℤ) else if j ∈ P i k then {-1, 1} else {0}).card =
      if j ∈ P i k then 2 else 1 := by
    intro j
    by_cases h : j = i
    · subst h; simp [notMem_P]
    · simp only [h, if_false]; split_ifs <;> simp
  simp only [this]
  rw [Finset.prod_ite_mem, Finset.prod_const, univ_inter, card_P i k hk]

theorem blk_sum {d : ℕ} (i : Fin d) (k : ℕ) (hk : k < d) (e : ℤ) :
    ∑ v ∈ blk i k e, v = fun j => if j = i then e * 2 ^ k else 0 := by
  funext j
  rw [Finset.sum_apply]
  by_cases hji : j = i
  · subst hji
    simp only [if_true]
    rw [Finset.sum_congr rfl (g := fun _ => e)]
    · rw [Finset.sum_const, card_blk j k hk, nsmul_eq_mul]; push_cast; ring
    · intro v hv
      have := (mem_blk.mp hv) j
      simpa using this
  · simp only [hji, if_false]
    by_cases hjP : j ∈ P i k
    · let σ : (Fin d → ℤ) → (Fin d → ℤ) := fun v => Function.update v j (-(v j))
      have hσ : ∀ v ∈ blk i k e, σ v ∈ blk i k e := by
        intro v hv
        rw [mem_blk] at hv ⊢
        intro l
        have := hv l
        by_cases hl : l = j
        · subst hl
          simp only [σ, Function.update_self, hji, if_false, hjP, if_true] at this ⊢
          rcases this with h | h <;> simp [h]
        · simpa [σ, Function.update_of_ne hl] using this
      have hinv : ∀ v, σ (σ v) = v := by
        intro v; funext l
        by_cases hl : l = j
        · subst hl; simp [σ]
        · simp [σ, Function.update_of_ne hl]
      have h2 : ∑ v ∈ blk i k e, v j = ∑ v ∈ blk i k e, -(v j) :=
        Finset.sum_nbij' σ σ hσ hσ (fun v _ => hinv v) (fun v _ => hinv v)
          (fun v _ => by simp [σ])
      rw [Finset.sum_neg_distrib] at h2
      linarith
    · apply Finset.sum_eq_zero
      intro v hv
      have := (mem_blk.mp hv) j
      simpa [hji, hjP] using this

theorem cd_eq_zero {d : ℕ} (i j : Fin d) : cd i j = 0 ↔ j = i := by
  unfold cd
  have := i.2; have := j.2
  constructor
  · intro h; apply Fin.ext; split_ifs at h <;> omega
  · rintro rfl; simp

theorem filter_cd {d : ℕ} (i : Fin d) (k : ℕ) (hk : k < d) :
    (univ.filter (fun j => cd i j ≤ k)).card = k + 1 := by
  have : univ.filter (fun j => cd i j ≤ k) = insert i (P i k) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, P]
    constructor
    · intro h
      by_cases h0 : cd i j = 0
      · left; exact (cd_eq_zero i j).mp h0
      · right; omega
    · rintro (rfl | ⟨_, h⟩)
      · rw [cd_self]; omega
      · exact h
  rw [this, card_insert_of_notMem (notMem_P i k), card_P i k hk]

theorem blk_disj {d : ℕ} (i i' : Fin d) (k k' : ℕ) (hk : k + 2 ≤ d) (hk' : k' + 2 ≤ d)
    (h : ∀ j : Fin d, cd i j ≤ k ↔ cd i' j ≤ k') : i = i' ∧ k = k' := by
  have hkk : k = k' := by
    have h1 := filter_cd i k (by omega)
    have h2 := filter_cd i' k' (by omega)
    have : univ.filter (fun j => cd i j ≤ k) = univ.filter (fun j => cd i' j ≤ k') := by
      ext j; simp [h j]
    rw [this] at h1
    omega
  subst hkk
  refine ⟨?_, rfl⟩
  by_contra hne
  have hab : i.val ≠ i'.val := fun h => hne (Fin.ext h)
  have ha := i.2; have hb := i'.2
  have e1 := (h i').mpr (by rw [cd_self]; omega)
  let j2 : Fin d := ⟨if i'.val + k < d then i'.val + k else
    if i'.val + k - d < d then i'.val + k - d else 0, by split_ifs <;> omega⟩
  have hj2 : j2.val = if i'.val + k < d then i'.val + k else
    if i'.val + k - d < d then i'.val + k - d else 0 := rfl
  have e2 := (h j2).mpr (by unfold cd; rw [hj2]; split_ifs <;> omega)
  let j1 : Fin d := ⟨if i.val = 0 then d - 1 else i.val - 1, by split_ifs <;> omega⟩
  have hj1 : j1.val = if i.val = 0 then d - 1 else i.val - 1 := rfl
  have e3 : ¬ cd i j1 ≤ k := by unfold cd; rw [hj1]; split_ifs <;> omega
  have e4 : ¬ cd i' j1 ≤ k := fun hh => e3 ((h j1).mpr hh)
  unfold cd at e1 e2 e4
  rw [hj2] at e2
  rw [hj1] at e4
  split_ifs at e1 e2 e4 <;> omega

theorem digits (K : ℕ) : ∀ n : ℤ, |n| ≤ 2 ^ K - 1 → ∃ e : ℕ → ℤ,
    (∀ k, e k = -1 ∨ e k = 0 ∨ e k = 1) ∧ n = ∑ k ∈ range K, e k * 2 ^ k := by
  induction K with
  | zero =>
    intro n hn
    refine ⟨fun _ => 0, fun _ => by simp, ?_⟩
    simp at hn ⊢
    exact hn
  | succ K ih =>
    intro n hn
    have hp : (0 : ℤ) < 2 ^ K := by positivity
    have hpow : (2 : ℤ) ^ (K + 1) = 2 * 2 ^ K := by ring
    rw [hpow] at hn
    have hn' := abs_le.mp hn
    obtain ⟨c, hc, hcn⟩ : ∃ c : ℤ, (c = -1 ∨ c = 0 ∨ c = 1) ∧ |n - c * 2 ^ K| ≤ 2 ^ K - 1 := by
      by_cases h1 : 2 ^ K ≤ n
      · exact ⟨1, by simp, by rw [abs_le]; constructor <;> linarith⟩
      · by_cases h2 : n ≤ -2 ^ K
        · exact ⟨-1, by simp, by rw [abs_le]; constructor <;> linarith⟩
        · exact ⟨0, by simp, by rw [abs_le]; constructor <;> linarith⟩
    obtain ⟨e, he, hsum⟩ := ih _ hcn
    refine ⟨Function.update e K c, ?_, ?_⟩
    · intro k
      by_cases hk : k = K
      · subst hk; simpa using hc
      · rw [Function.update_of_ne hk]; exact he k
    · rw [Finset.sum_range_succ, Function.update_self]
      have : ∑ k ∈ range K, Function.update e K c k * 2 ^ k = ∑ k ∈ range K, e k * 2 ^ k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Function.update_of_ne (by simp at hk; omega)]
      rw [this, ← hsum]; ring

theorem supp_blk {d : ℕ} {i : Fin d} {k : ℕ} {e : ℤ} {v : Fin d → ℤ} (hv : v ∈ blk i k e)
    (he : e ≠ 0) (j : Fin d) : v j ≠ 0 ↔ cd i j ≤ k := by
  have := (mem_blk.mp hv) j
  by_cases hji : j = i
  · subst hji; simp only [if_true] at this; rw [this, cd_self]; simp [he]
  · simp only [hji, if_false] at this
    have h0 : cd i j ≠ 0 := fun h => hji ((cd_eq_zero i j).mp h)
    by_cases hjP : j ∈ P i k
    · simp only [hjP, if_true] at this
      simp only [P, mem_filter, mem_univ, true_and] at hjP
      rcases this with h | h <;> simp [h, hjP.2]
    · simp only [hjP, if_false] at this
      simp only [P, mem_filter, mem_univ, true_and, not_and, not_le] at hjP
      simp only [this, ne_eq, not_true_eq_false, false_iff, not_le]
      exact hjP (by omega)

theorem part1_big (d : ℕ) (hd : 3 ≤ d) (z : Fin d → ℤ) (hz : ∀ i, |z i| ≤ 2 ^ (d - 1) - 1) :
    z ∈ subsetSums d := by
  choose e he hsum using fun i => digits (d - 1) (z i) (hz i)
  let I := (univ : Finset (Fin d)) ×ˢ range (d - 1)
  let F : Fin d × ℕ → Finset (Fin d → ℤ) := fun p =>
    if e p.1 p.2 = 0 then ∅ else blk p.1 p.2 (e p.1 p.2)
  have hdisj : (I : Set (Fin d × ℕ)).PairwiseDisjoint F := by
    intro p hp q hq hpq
    show Disjoint (F p) (F q)
    simp only [F]
    split_ifs with h1 h2 h2
    · exact disjoint_empty_left _
    · exact disjoint_empty_left _
    · exact disjoint_empty_right _
    · rw [Finset.disjoint_left]
      intro v hvp hvq
      have hp' : p.2 < d - 1 := by simpa [I] using hp
      have hq' : q.2 < d - 1 := by simpa [I] using hq
      have hh : ∀ j, cd p.1 j ≤ p.2 ↔ cd q.1 j ≤ q.2 := fun j =>
        (supp_blk hvp h1 j).symm.trans (supp_blk hvq h2 j)
      obtain ⟨a, b⟩ := blk_disj p.1 q.1 p.2 q.2 (by omega) (by omega) hh
      exact hpq (Prod.ext a b)
  refine ⟨I.biUnion F, ?_, ?_⟩
  · intro v hv l
    obtain ⟨p, hp, hvp⟩ := mem_biUnion.mp hv
    simp only [F] at hvp
    split_ifs at hvp with h1
    · simp at hvp
    · have := (mem_blk.mp hvp) l
      split_ifs at this
      · rcases he p.1 p.2 with h | h | h
        · simp [this, h]
        · exact absurd h h1
        · simp [this, h]
      · rcases this with h | h <;> simp [h]
      · simp [this]
  · rw [sum_biUnion hdisj]
    have hF : ∀ p ∈ I, ∑ v ∈ F p, v = fun j => if j = p.1 then e p.1 p.2 * 2 ^ p.2 else 0 := by
      intro p hp
      have hp' : p.2 < d - 1 := by simpa [I] using hp
      simp only [F]
      split_ifs with h1
      · funext j; simp [h1]
      · exact blk_sum p.1 p.2 (by omega) _
    rw [Finset.sum_congr rfl hF]
    funext j
    rw [Finset.sum_apply, Finset.sum_product, Finset.sum_comm]
    simp only [Finset.sum_ite_eq, mem_univ, if_true]
    exact hsum j

theorem mk2 (z : Fin 2 → ℤ) (S : Finset (Fin 2 → ℤ))
    (h1 : ∀ v ∈ S, ∀ i, v i ∈ ({-1, 0, 1} : Finset ℤ)) (h2 : z = ∑ v ∈ S, v) :
    z ∈ subsetSums 2 := by
  refine ⟨S, fun v hv i => ?_, h2⟩
  have := h1 v hv i
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact this

theorem part1_two (z : Fin 2 → ℤ) (hz : ∀ i, |z i| ≤ 2) : z ∈ subsetSums 2 := by
  have h0 : z = ![z 0, z 1] := by funext i; fin_cases i <;> rfl
  have ha := abs_le.mp (hz 0)
  have hb := abs_le.mp (hz 1)
  rw [h0]
  generalize z 0 = a at ha ⊢
  generalize z 1 = b at hb ⊢
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have hA : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hB : b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases hA with rfl | rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl | rfl
  · exact mk2 _ ({![-1, -1], ![-1, 0], ![0, -1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![-1, -1], ![-1, 0]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![-1, -1], ![-1, 1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![-1, 0], ![-1, 1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![-1, 0], ![-1, 1], ![0, 1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![-1, -1], ![0, -1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![-1, -1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![-1, 0]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![-1, 1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![-1, 1], ![0, 1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![-1, -1], ![1, -1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![0, -1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ (∅ : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![0, 1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![-1, 1], ![1, 1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![0, -1], ![1, -1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![1, -1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![1, 0]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![1, 1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![0, 1], ![1, 1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![0, -1], ![1, -1], ![1, 0]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![1, -1], ![1, 0]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![1, -1], ![1, 1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![1, 0], ![1, 1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)
  · exact mk2 _ ({![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ℤ)) (by decide) (by decide)

theorem part1 (d : ℕ) (hd : 2 ≤ d) (z : Fin d → ℤ)
    (hz : ∀ i, |z i| ≤ ((2 ^ (d - 2) + 1 : ℕ) : ℤ)) : z ∈ subsetSums d := by
  rcases Nat.lt_or_ge d 3 with h | h
  · obtain rfl : d = 2 := by omega
    exact part1_two z (fun i => by simpa using hz i)
  · apply part1_big d h z
    intro i
    refine le_trans (hz i) ?_
    have : (2 : ℤ) ^ (d - 1) = 2 * 2 ^ (d - 2) := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]; ring
    have h4 : (2 : ℤ) ≤ 2 ^ (d - 2) := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (d - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast
    rw [this]; linarith

def Vf (d : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ => ({-1, 0, 1} : Finset ℤ))

theorem mem_Vf {d : ℕ} {v : Fin d → ℤ} (hv : ∀ i, v i ∈ ({-1, 0, 1} : Set ℤ)) : v ∈ Vf d := by
  simp only [Vf, Fintype.mem_piFinset]
  intro i
  have := hv i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact this

theorem card_Vf_filter (d : ℕ) (i : Fin d) (a : ℤ) (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) :
    ((Vf d).filter (fun v => v i = a)).card = 3 ^ (d - 1) := by
  rw [Vf, Fintype.card_filter_piFinset_const_eq_of_mem _ _ ha]
  simp

theorem part4 (d : ℕ) (z : Fin d → ℤ) (hz : z ∈ subsetSums d) (i : Fin d) :
    |z i| ≤ ((3 ^ (d - 1) : ℕ) : ℤ) := by
  obtain ⟨S, hS, rfl⟩ := hz
  have hSV : S ⊆ Vf d := fun v hv => mem_Vf (hS v hv)
  rw [Finset.sum_apply, abs_le]
  have hv : ∀ v ∈ S, v i = -1 ∨ v i = 0 ∨ v i = 1 := by
    intro v hv
    have := hS v hv i
    simpa using this
  constructor
  · have h1 : ∑ v ∈ S, (-(if v i = -1 then (1 : ℤ) else 0)) ≤ ∑ v ∈ S, v i := by
      apply Finset.sum_le_sum
      intro v hvS
      rcases hv v hvS with h | h | h <;> simp [h]
    rw [Finset.sum_neg_distrib, Finset.sum_boole] at h1
    have h2 : (S.filter (fun v => v i = -1)).card ≤ 3 ^ (d - 1) := by
      rw [← card_Vf_filter d i (-1) (by simp)]
      exact Finset.card_le_card (Finset.filter_subset_filter _ hSV)
    have h3 : ((S.filter (fun v => v i = -1)).card : ℤ) ≤ ((3 ^ (d - 1) : ℕ) : ℤ) := by
      exact_mod_cast h2
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h3 h1 ⊢
    linarith
  · have h1 : ∑ v ∈ S, v i ≤ ∑ v ∈ S, (if v i = 1 then (1 : ℤ) else 0) := by
      apply Finset.sum_le_sum
      intro v hvS
      rcases hv v hvS with h | h | h <;> simp [h]
    rw [Finset.sum_boole] at h1
    have h2 : (S.filter (fun v => v i = 1)).card ≤ 3 ^ (d - 1) := by
      rw [← card_Vf_filter d i 1 (by simp)]
      exact Finset.card_le_card (Finset.filter_subset_filter _ hSV)
    have h3 : ((S.filter (fun v => v i = 1)).card : ℤ) ≤ ((3 ^ (d - 1) : ℕ) : ℤ) := by
      exact_mod_cast h2
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h3 h1 ⊢
    linarith

theorem part5 (d : ℕ) (hd : 2 ≤ d) :
    ∃ z ∈ subsetSums d, ∃ i : Fin d, z i = ((3 ^ (d - 1) : ℕ) : ℤ) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let S := (Vf d).filter (fun v => v i0 = 1)
  refine ⟨∑ v ∈ S, v, ⟨S, ?_, rfl⟩, i0, ?_⟩
  · intro v hv l
    have := (Finset.mem_filter.mp hv).1
    simp only [Vf, Fintype.mem_piFinset] at this
    have := this l
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    simpa using this
  · rw [Finset.sum_apply, Finset.sum_congr rfl (g := fun _ => (1 : ℤ))]
    · rw [Finset.sum_const, card_Vf_filter d i0 1 (by simp)]; simp
    · intro v hv; exact (Finset.mem_filter.mp hv).2

theorem n2_sq {d : ℕ} (x : Fin d → ℝ) : norm2 x ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))

theorem n2_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ norm2 x := Real.sqrt_nonneg _

theorem n2_add_le {d : ℕ} (x y : Fin d → ℝ) : norm2 (x + y) ≤ norm2 x + norm2 y := by
  have hcs : ∑ i, x i * y i ≤ norm2 x * norm2 y := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
    rw [← n2_sq, ← n2_sq, ← mul_pow] at h
    exact (abs_le_of_sq_le_sq' h (mul_nonneg (n2_nonneg x) (n2_nonneg y))).2
  have h2 : norm2 (x + y) ^ 2 ≤ (norm2 x + norm2 y) ^ 2 := by
    rw [n2_sq, add_sq, n2_sq, n2_sq]
    have : ∑ i, (x + y) i ^ 2 = ∑ i, x i ^ 2 + 2 * ∑ i, x i * y i + ∑ i, y i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; simp only [Pi.add_apply]; ring
    rw [this]; nlinarith [hcs]
  nlinarith [n2_nonneg (x + y), n2_nonneg x, n2_nonneg y]

theorem n2_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) : norm2 (fun i => c * x i) = |c| * norm2 x := by
  unfold norm2
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c), Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro i _; ring

theorem n2_le {d : ℕ} (x : Fin d → ℝ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i, |x i| ≤ B) :
    norm2 x ≤ Real.sqrt d * B := by
  unfold norm2
  rw [← Real.sqrt_sq hB, ← Real.sqrt_mul (Nat.cast_nonneg d)]
  apply Real.sqrt_le_sqrt
  calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin d, B ^ 2 := by
        apply Finset.sum_le_sum; intro i _
        exact sq_le_sq' (abs_le.mp (h i)).1 (abs_le.mp (h i)).2
    _ = d * B ^ 2 := by simp

theorem n2_sub_comm {d : ℕ} (x y : Fin d → ℝ) : norm2 (x - y) = norm2 (y - x) := by
  unfold norm2; congr 1; apply Finset.sum_congr rfl; intro i _; simp only [Pi.sub_apply]; ring

theorem n2_tri {d : ℕ} (x y z : Fin d → ℝ) : norm2 (x - z) ≤ norm2 (x - y) + norm2 (y - z) := by
  have := n2_add_le (x - y) (y - z)
  simpa using this

theorem n2_rev {d : ℕ} (x y : Fin d → ℝ) : |norm2 x - norm2 y| ≤ norm2 (x - y) := by
  rw [abs_le]
  constructor
  · have := n2_add_le (y - x) x
    simp only [sub_add_cancel] at this
    rw [n2_sub_comm] at this; linarith
  · have := n2_add_le (x - y) y
    simp only [sub_add_cancel] at this; linarith

theorem M_ge (d : ℕ) (hd : 2 ≤ d) : (d : ℝ) ≤ ((2 ^ (d - 2) + 1 : ℕ) : ℝ) := by
  have h := Nat.lt_two_pow_self (n := d - 2)
  exact_mod_cast (by omega : d ≤ 2 ^ (d - 2) + 1)

theorem part2 (d : ℕ) (hd : 2 ≤ d) (x : Fin d → ℝ) (hx : norm2 x = 1) :
    ∃ u ∈ Vsum d, norm2 (x - u) ≤ Real.sqrt d / ((2 ^ (d - 2) + 1 : ℕ) : ℝ) := by
  set M : ℝ := ((2 ^ (d - 2) + 1 : ℕ) : ℝ) with hMdef
  have hMd := M_ge d hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hM : 0 < M := by linarith
  let z : Fin d → ℤ := fun i => round (M * x i)
  have hz1 : ∀ i, |M * x i - z i| ≤ 1 / 2 := fun i => abs_sub_round _
  have hxi : ∀ i, |x i| ≤ 1 := by
    intro i
    have h1 : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
      Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← n2_sq, hx] at h1
    exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  have hzb : ∀ i, |z i| ≤ ((2 ^ (d - 2) + 1 : ℕ) : ℤ) := by
    intro i
    have h1 : (|z i| : ℝ) < M + 1 := by
      have := hz1 i
      have h2 : |M * x i| ≤ M := by rw [abs_mul, abs_of_pos hM]; nlinarith [hxi i, abs_nonneg (x i)]
      have h3 : |(z i : ℝ)| ≤ |M * x i| + |M * x i - z i| := by
        have := abs_sub_abs_le_abs_sub (z i : ℝ) (M * x i)
        rw [abs_sub_comm (z i : ℝ)] at this; linarith
      linarith
    have h4 : ((|z i| : ℤ) : ℝ) < (((2 ^ (d - 2) + 1 : ℕ) : ℤ) : ℝ) + 1 := by
      push_cast; push_cast at h1 hMdef; rw [hMdef] at h1; exact h1
    have h5 : |z i| < ((2 ^ (d - 2) + 1 : ℕ) : ℤ) + 1 := by exact_mod_cast h4
    omega
  have hzS := part1 d hd z hzb
  let w : Fin d → ℝ := fun i => (z i : ℝ)
  have hMx : norm2 (fun i => M * x i) = M := by rw [n2_smul, abs_of_pos hM, hx, mul_one]
  have hdiff : norm2 ((fun i => M * x i) - w) ≤ Real.sqrt d * (1 / 2) :=
    n2_le _ _ (by norm_num) (fun i => by simpa [w] using hz1 i)
  have hsd : Real.sqrt d ≤ d := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hz0 : z ≠ 0 := by
    intro h0
    have hw0 : w = 0 := by funext i; simp [w, h0]
    rw [hw0, sub_zero, hMx] at hdiff
    linarith
  have hn : 0 < norm2 w := by
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra hc; push Not at hc; exact hz0 (funext hc)
    apply Real.sqrt_pos.mpr
    have : 0 < w i ^ 2 := by
      have : (w i) ≠ 0 := by simp [w, hi]
      positivity
    exact lt_of_lt_of_le this
      (Finset.single_le_sum (f := fun j => w j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  set n := norm2 w with hndef
  refine ⟨fun i => w i / n, ⟨z, hzS, hz0, fun i => rfl⟩, ?_⟩
  have e1 : norm2 (x - fun i => w i / M) = M⁻¹ * norm2 ((fun i => M * x i) - w) := by
    rw [← abs_of_pos (inv_pos.mpr hM), ← n2_smul]
    congr 1; funext i; simp only [Pi.sub_apply]; field_simp
  have e2 : norm2 ((fun i => w i / M) - fun i => w i / n) = |M⁻¹ - n⁻¹| * n := by
    rw [hndef, ← n2_smul]
    congr 1; funext i; simp only [Pi.sub_apply]; ring
  have e3 : |n - M| ≤ Real.sqrt d * (1 / 2) := by
    rw [← hMx, abs_sub_comm]
    exact le_trans (n2_rev _ _) hdiff
  have e4 : |M⁻¹ - n⁻¹| * n = |n - M| / M := by
    rw [show M⁻¹ - n⁻¹ = (n - M) / (M * n) by field_simp, abs_div, abs_of_pos (mul_pos hM hn)]
    field_simp
  calc norm2 (x - fun i => w i / n)
      ≤ norm2 (x - fun i => w i / M) + norm2 ((fun i => w i / M) - fun i => w i / n) :=
        n2_tri _ _ _
    _ ≤ M⁻¹ * (Real.sqrt d * (1 / 2)) + (Real.sqrt d * (1 / 2)) / M := by
        rw [e1, e2, e4]
        gcongr
    _ = Real.sqrt d / M := by field_simp; ring

theorem sq_comb {d : ℕ} (f g : Fin d → ℝ) (α β : ℝ) :
    ∑ i, (α * f i + β * g i) ^ 2 =
      α ^ 2 * ∑ i, f i ^ 2 + 2 * α * β * ∑ i, f i * g i + β ^ 2 * ∑ i, g i ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

theorem part3 (d : ℕ) (hd : 2 ≤ d) (u : Fin d → ℝ) (hu : u ∈ Vsum d) :
    ∃ u' ∈ Vsum d, u' ≠ u ∧
      norm2 (u - u') ≤ 3 * Real.sqrt d / ((2 ^ (d - 2) + 1 : ℕ) : ℝ) := by
  set M : ℝ := ((2 ^ (d - 2) + 1 : ℕ) : ℝ) with hMdef
  have hMd := M_ge d hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hM : 0 < M := by linarith
  obtain ⟨z, hzS, hz0, hu⟩ := hu
  set w : Fin d → ℝ := fun j => (z j : ℝ) with hw
  set n := norm2 w with hndef
  obtain ⟨p, hp⟩ : ∃ p, z p ≠ 0 := by
    by_contra hc; push Not at hc; exact hz0 (funext hc)
  have hn : 0 < n := by
    apply Real.sqrt_pos.mpr
    have : 0 < w p ^ 2 := by
      have : (w p) ≠ 0 := by simp [w, hp]
      positivity
    exact lt_of_lt_of_le this
      (Finset.single_le_sum (f := fun j => w j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ p))
  have hu' : u = fun i => n⁻¹ * w i := by
    funext i; rw [hu i, div_eq_inv_mul]
  have hu1 : ∑ i, u i ^ 2 = 1 := by
    rw [← n2_sq, hu', n2_smul, abs_of_pos (inv_pos.mpr hn), ← hndef, inv_mul_cancel₀ hn.ne']
    norm_num
  have hup : u p ≠ 0 := by
    rw [hu p]; exact div_ne_zero (by simp [hp]) hn.ne'
  let q : Fin d := if p.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hpq : p ≠ q := by
    intro h
    have := congrArg Fin.val h
    simp only [q] at this
    split_ifs at this with h1 <;> simp_all
  let v : Fin d → ℝ := fun i => if i = p then u q else if i = q then -u p else 0
  have sumv : ∀ f : Fin d → ℝ, ∑ i, f i * v i = f p * u q + f q * (-u p) := by
    intro f
    rw [Finset.sum_eq_add p q hpq]
    · simp [v, hpq.symm]
    · intro c _ hc; simp [v, hc.1, hc.2]
    · simp
    · simp
  have huv : ∑ i, u i * v i = 0 := by rw [sumv]; ring
  have hvv : ∑ i, v i ^ 2 = u q ^ 2 + u p ^ 2 := by
    have : ∀ i, v i ^ 2 = v i * v i := fun i => sq _
    simp_rw [this]
    rw [sumv]; simp [v, hpq.symm]; ring
  set nv := norm2 v with hnvdef
  have hnv : 0 < nv := by
    apply Real.sqrt_pos.mpr
    rw [hvv]; have := pow_pos (abs_pos.mpr hup) 2; rw [sq_abs] at this; nlinarith [sq_nonneg (u q)]
  let vh : Fin d → ℝ := fun i => nv⁻¹ * v i
  have huvh : ∑ i, u i * vh i = 0 := by
    simp only [vh]
    rw [show (∑ i, u i * (nv⁻¹ * v i)) = nv⁻¹ * ∑ i, u i * v i by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring, huv, mul_zero]
  have hvh1 : ∑ i, vh i ^ 2 = 1 := by
    rw [← n2_sq]
    simp only [vh]
    rw [n2_smul, abs_of_pos (inv_pos.mpr hnv), ← hnvdef, inv_mul_cancel₀ hnv.ne']
    norm_num
  set a : ℝ := 1 - 2 * d / M ^ 2 with ha
  have hM2 : (d : ℝ) ≤ M ^ 2 := by nlinarith
  have ha1 : a ^ 2 ≤ 1 := by
    have h1 : 0 ≤ 2 * d / M ^ 2 := by positivity
    have h2 : 2 * d / M ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    nlinarith
  set b : ℝ := Real.sqrt (1 - a ^ 2) with hb
  have hb2 : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by linarith)
  let X : Fin d → ℝ := fun i => a * u i + b * vh i
  have hX : norm2 X = 1 := by
    unfold norm2
    rw [sq_comb, hu1, huvh, hvh1, hb2]; simp
  have hXu : norm2 (X - u) = 2 * Real.sqrt d / M := by
    have : X - u = fun i => (a - 1) * u i + b * vh i := by
      funext i; simp only [X, Pi.sub_apply]; ring
    rw [this]
    unfold norm2
    rw [sq_comb, hu1, huvh, hvh1, hb2]
    rw [show (a - 1) ^ 2 * 1 + 2 * (a - 1) * b * 0 + (1 - a ^ 2) * 1 = (2 * Real.sqrt d / M) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), ha]; field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  obtain ⟨u', hu'V, hXu'⟩ := part2 d hd X hX
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
  refine ⟨u', hu'V, ?_, ?_⟩
  · intro h
    rw [h, hXu] at hXu'
    have : 2 * Real.sqrt d / M ≤ Real.sqrt d / M := hXu'
    rw [div_le_div_iff_of_pos_right hM] at this
    linarith
  · calc norm2 (u - u') ≤ norm2 (u - X) + norm2 (X - u') := n2_tri _ _ _
      _ ≤ 2 * Real.sqrt d / M + Real.sqrt d / M := by
          rw [n2_sub_comm, hXu]; linarith
      _ = 3 * Real.sqrt d / M := by ring

end OMA.X_mo_360487

open OMA.X_mo_360487 OMA.S_mo_360487 in
theorem OMA.solution : type_of% @OMA.S_mo_360487.main := by
  intro d hd
  exact ⟨part1 d hd, part2 d hd, part3 d hd, part4 d, part5 d hd⟩
