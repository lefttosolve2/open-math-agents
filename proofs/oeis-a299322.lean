import OMAStatements.S_oeis_a299322

namespace OMA.S_oeis_a299322

def seed : List (List ℕ) :=
  [[2], [3], [2,2], [2,3], [3,2], [2,2,2], [3,3], [3,2,2],
   [2,2,3], [2,3,2], [3,2,3], [3,3,2]]

def tower (n : ℕ) : List ℕ :=
  if n < 12 then seed.getD n [] else
    (if n % 2 = 0 then 2 else 3) :: tower (n / 2 - 1)
termination_by n
decreasing_by omega

lemma tower_seed {n : ℕ} (h : n < 12) : tower n = seed.getD n [] := by
  rw [tower, if_pos h]

lemma tower_even (m : ℕ) (h : 5 ≤ m) : tower (2*m+2) = 2 :: tower m := by
  rw [tower]
  have h₁ : ¬ 2*m+2 < 12 := by omega
  have h₂ : (2*m+2) % 2 = 0 := by omega
  simp [h₁,h₂]

lemma tower_odd (m : ℕ) (h : 5 ≤ m) : tower (2*m+3) = 3 :: tower m := by
  rw [tower]
  have h₁ : ¬ 2*m+3 < 12 := by omega
  have h₃ : (2*m+3) / 2 - 1 = m := by omega
  simp [h₁,h₃]

lemma tower_cases (n : ℕ) (h : 12 ≤ n) :
    ∃ m, 5 ≤ m ∧ m < n ∧ (n = 2*m+2 ∨ n = 2*m+3) := by
  refine ⟨n/2-1, ?_, ?_, ?_⟩ <;> omega

@[simp] lemma val_cons (c : ℕ) (s : List ℕ) : val (c::s) = c ^ val s := by
  cases s <;> simp [val]

lemma tower_ok (n : ℕ) : IsTower (tower n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 12
    · rw [tower_seed h]
      interval_cases n <;> simp [seed, IsTower]
    · obtain ⟨m, hm, hmn, rfl | rfl⟩ := tower_cases n (by omega)
      · have ht := ih m hmn
        rw [tower_even m hm]
        simp [IsTower] at ht ⊢
        exact ht.2
      · have ht := ih m hmn
        rw [tower_odd m hm]
        simp [IsTower] at ht ⊢
        exact ht.2

lemma tower_cover (s : List ℕ) (h : IsTower s) : ∃ n, tower n = s := by
  induction s with
  | nil => exact (h.1 rfl).elim
  | cons c s ih =>
    have hc := h.2 c (by simp)
    cases s with
    | nil =>
      obtain rfl | rfl := hc
      · exact ⟨0, tower_seed (by decide)⟩
      · exact ⟨1, tower_seed (by decide)⟩
    | cons d t =>
      obtain ⟨m, hm⟩ := ih ⟨by simp, fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩
      change tower m = d :: t at hm
      rw [← hm]
      by_cases h5 : 5 ≤ m
      · obtain rfl | rfl := hc
        · exact ⟨2*m+2, tower_even m h5⟩
        · exact ⟨2*m+3, tower_odd m h5⟩
      · have hs (a b : ℕ) (ha : a < 12) (hb : b < 12)
            (e : seed.getD a [] = c :: seed.getD b []) : tower a = c :: tower b := by
          rwa [tower_seed ha, tower_seed hb]
        obtain rfl | rfl := hc <;> interval_cases m
        · exact ⟨2, hs 2 0 (by decide) (by decide) rfl⟩
        · exact ⟨3, hs 3 1 (by decide) (by decide) rfl⟩
        · exact ⟨5, hs 5 2 (by decide) (by decide) rfl⟩
        · exact ⟨8, hs 8 3 (by decide) (by decide) rfl⟩
        · exact ⟨9, hs 9 4 (by decide) (by decide) rfl⟩
        · exact ⟨4, hs 4 0 (by decide) (by decide) rfl⟩
        · exact ⟨6, hs 6 1 (by decide) (by decide) rfl⟩
        · exact ⟨7, hs 7 2 (by decide) (by decide) rfl⟩
        · exact ⟨10, hs 10 3 (by decide) (by decide) rfl⟩
        · exact ⟨11, hs 11 4 (by decide) (by decide) rfl⟩

lemma scale₂ (x : ℕ) (h : 2 ≤ x) : 2 * 2^x ≤ 3^x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.add_succ, pow_succ, pow_succ]
    omega

lemma scale₃ (x : ℕ) (h : 3 ≤ x) : 2 * 3^x ≤ 4^x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.add_succ, pow_succ, pow_succ]
    omega

lemma val_ge_three (n : ℕ) (hn : 2 ≤ n) : 3 ≤ val (tower n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 12
    · rw [tower_seed h]
      interval_cases n <;> decide
    · obtain ⟨m, hm, hmn, rfl | rfl⟩ := tower_cases n (by omega)
      · rw [tower_even m hm, val_cons]
        exact le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by have := ih m hmn (by omega); omega))
      · rw [tower_odd m hm, val_cons]
        exact le_trans (by decide : 3 ≤ 3^2) (Nat.pow_le_pow_right (by decide) (by have := ih m hmn (by omega); omega))

lemma tower_doubles (n : ℕ) (hn : 6 ≤ n) :
    2 * val (tower n) ≤ val (tower (n+1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 11
    · interval_cases n <;> rw [tower_seed (by decide), tower_seed (by decide)] <;> decide
    · by_cases h11 : n = 11
      · subst n
        rw [tower_seed (by decide), show (11+1 : ℕ) = 2*5+2 by decide, tower_even 5 (by decide),
          tower_seed (by decide)]
        decide
      · obtain ⟨m, hm, hmn, rfl | rfl⟩ := tower_cases n (by omega)
        · rw [tower_even m hm, show 2*m+2+1 = 2*m+3 by omega, tower_odd m hm, val_cons, val_cons]
          exact scale₂ _ (by have := val_ge_three m (by omega); omega)
        · rw [tower_odd m hm, show 2*m+3+1 = 2*(m+1)+2 by omega, tower_even (m+1) (by omega), val_cons, val_cons]
          by_cases h5 : m = 5
          · subst m
            rw [tower_seed (by decide), tower_seed (by decide)]
            decide
          · have hh := ih m hmn (by omega)
            calc
              2 * 3 ^ val (tower m) ≤ 4 ^ val (tower m) := scale₃ _ (val_ge_three m (by omega))
              _ = 2 ^ (2 * val (tower m)) := by rw [pow_mul]; rfl
              _ ≤ _ := Nat.pow_le_pow_right (by decide) hh

lemma tower_mono : StrictMono (fun n => val (tower n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : n < 6
  · interval_cases n <;> rw [tower_seed (by decide), tower_seed (by decide)] <;> decide
  · have := tower_doubles n (by omega)
    have := val_ge_three n (by omega)
    change val (tower n) < val (tower (n+1))
    omega

lemma rank_tower (n : ℕ) : rank (tower n) = n+1 := by
  have hs : {s : List ℕ | IsTower s ∧ val s ≤ val (tower n)} = tower '' ((Finset.range (n+1) : Finset ℕ) : Set ℕ) := by
    ext s
    constructor
    · rintro ⟨ht, hv⟩
      obtain ⟨m, rfl⟩ := tower_cover s ht
      refine ⟨m, ?_, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (tower_mono.le_iff_le.mp hv))
    · rintro ⟨m, hm, rfl⟩
      exact ⟨tower_ok m, tower_mono.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hm))⟩
  have hi : Function.Injective tower := fun _ _ he => tower_mono.injective (congrArg val he)
  rw [rank, hs, Set.ncard_image_of_injective _ hi, Set.ncard_coe_finset, Finset.card_range]

@[simp] lemma alt_single (x : ℕ) : Alternating [x] := by simp [Alternating]

@[simp] lemma alt_cons_cons (x y : ℕ) (t : List ℕ) :
    Alternating (x::y::t) ↔ x ≠ y ∧ Alternating (y::t) := by
  constructor
  · intro h
    constructor
    · simpa using h 0 (by simp)
    · intro i hi
      simpa using h (i+1) (by simpa using hi)
  · rintro ⟨h, ht⟩ i hi
    cases i with
    | zero => simpa using h
    | succ i => simpa using ht i (by simpa using hi)

lemma alt_cons (c : ℕ) (t : List ℕ) (ht : t ≠ []) :
    Alternating (c::t) ↔ c ≠ t.headD 0 ∧ Alternating t := by
  cases t with
  | nil => contradiction
  | cons d t => simp

def off (k : ℕ) : ℕ := if k % 4 = 0 ∨ k % 4 = 3 then 3 else 2

lemma off_pair (k : ℕ) : off (k+2) + off k = 5 := by
  unfold off
  split <;> split <;> omega

lemma off_bounds (k : ℕ) : 2 ≤ off k ∧ off k ≤ 3 := by
  unfold off
  split <;> omega

def sel : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 4
  | 4 => 9
  | 5 => 10
  | k+6 => 2*sel (k+4) + off (k+4)

lemma sel_step (k : ℕ) (hk : 4 ≤ k) : sel (k+2) = 2*sel k + off k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 4+i+2=i+6 by omega, show 4+i=i+4 by omega, sel]

lemma sel_mono : StrictMono sel := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 6
    · interval_cases n <;> decide
    · let k := n-2
      have hk : 4 ≤ k := by dsimp [k]; omega
      have he : n = k+2 := by dsimp [k]; omega
      have hi := ih k (show k < n by dsimp [k]; omega)
      rw [he, show k+2+1=k+1+2 by omega, sel_step _ hk, sel_step (k+1) (by omega)]
      have := off_bounds k
      have := off_bounds (k+1)
      omega

lemma sel_extend (k : ℕ) (hk : 4 ≤ k) : tower (sel (k+2)) = off k :: tower (sel k) := by
  have hm : 5 ≤ sel k := by
    have h := sel_mono.monotone hk
    change 9 ≤ sel k at h
    omega
  rw [sel_step k hk]
  have hb := off_bounds k
  obtain ho|ho : off k = 2 ∨ off k = 3 := by omega
  · rw [ho, tower_even _ hm]
  · rw [ho, tower_odd _ hm]

lemma sel_alt_head (k : ℕ) :
    Alternating (tower (sel k)) ∧ (4 ≤ k → (tower (sel k)).headD 0 = 5 - off k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 6
    · interval_cases k <;> norm_num [sel, tower_seed, seed, List.getD, off]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
      have hi : 4 ≤ i := by omega
      have hh := ih i (by omega)
      rw [show 2+i=i+2 by omega, sel_extend i hi, alt_cons _ _ (tower_ok _).1]
      simp only [List.headD_cons, hh.2 hi]
      have hb := off_bounds i
      have hp := off_pair i
      exact ⟨⟨by omega, hh.1⟩, fun _ => by omega⟩

lemma sel_cover (n : ℕ) (h : Alternating (tower n)) : ∃ k, sel k = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 12
    · interval_cases n <;> norm_num [tower_seed, seed, List.getD] at h
      all_goals first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩
    · obtain ⟨m,hm,hmn,he⟩ := tower_cases n (by omega)
      have aux (c : ℕ) (hc : c=2∨c=3) (he' : n = 2*m+c)
          (ht : tower n = c :: tower m) : ∃ k, sel k = n := by
        have h' := (alt_cons c _ (tower_ok m).1).mp (by simpa only [ht] using h)
        obtain ⟨k,hk⟩ := ih m hmn h'.2
        have hk4 : 4 ≤ k := by
          by_contra! hc4
          interval_cases k <;> norm_num [sel] at hk <;> omega
        have hh := (sel_alt_head k).2 hk4
        rw [hk] at hh
        have hneq := h'.1
        have hb := off_bounds k
        have hc' : c = off k := by omega
        exact ⟨k+2, by rw [sel_step k hk4, hk, ←hc', ←he']⟩
      rcases he with he|he
      · exact aux 2 (Or.inl rfl) he (by rw [he, tower_even m hm])
      · exact aux 3 (Or.inr rfl) he (by rw [he, tower_odd m hm])

lemma auxNth (p : ℕ → Prop) (h : ∀ r, p r ↔ ∃ k, sel k + 1 = r) (n : ℕ) :
    Nat.nth p n = sel n + 1 := by
  let f : ℕ → ℕ := fun k => sel k + 1
  have hm : StrictMono f := fun i j hij => Nat.succ_lt_succ (sel_mono hij)
  have hr : Set.range f = Set.ofPred p := by
    ext r
    exact (h r).symm
  have hinf : (Set.ofPred p).Infinite := hr ▸ Set.infinite_range_of_injective hm.injective
  have hall (k : ℕ) (hf : (Set.ofPred p).Finite) : k < hf.toFinset.card := (hinf hf).elim
  symm
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := p) f _ _ (hm.strictMonoOn _) (hall n)
  · intro r hr
    obtain ⟨k, hk⟩ := (h r).mp hr
    exact ⟨k, hall k, hk⟩
  · intro k _
    exact (h _).mpr ⟨k,rfl⟩

lemma a_succ (k : ℕ) : a (k+1) = sel k + 1 := by
  unfold a
  rw [show k+1-1=k by omega]
  apply auxNth
  intro r
  constructor
  · rintro ⟨t, ht, ha, hr⟩
    obtain ⟨n, rfl⟩ := tower_cover t ht
    obtain ⟨j,rfl⟩ := sel_cover n ha
    exact ⟨j, (rank_tower _).symm.trans hr⟩
  · rintro ⟨j, rfl⟩
    exact ⟨tower (sel j), tower_ok _, (sel_alt_head j).1, rank_tower _⟩

def seq : ℕ → ℤ
  | 0 => 0
  | k+1 => (sel k : ℤ) + 1

lemma seq_eq (n : ℕ) : seq n = if n = 0 then 0 else (a n : ℤ) := by
  cases n with
  | zero => rfl
  | succ k => simp [seq, a_succ]

lemma seq_eq_pos (n : ℕ) (h : n ≠ 0) : seq n = (a n : ℤ) := by
  rw [seq_eq, if_neg h]

lemma seq_four (k : ℕ) (hk : 4 ≤ k) : seq (k+5) - seq (k+3) - 2*seq (k+1) = 3 := by
  change (sel (k+4):ℤ)+1 - ((sel (k+2):ℤ)+1) - 2*((sel k:ℤ)+1) = 3
  rw [show k+4=k+2+2 by omega, sel_step (k+2) (by omega), sel_step k hk]
  have h := off_pair k
  push_cast
  omega

lemma seq_rec (n : ℕ) (hn : 10 ≤ n) :
    seq n = seq (n-1) + seq (n-2) - seq (n-3) + 2*seq (n-4) - 2*seq (n-5) := by
  have h₁ := seq_four (n-5) (by omega)
  have h₂ := seq_four (n-6) (by omega)
  rw [show n-5+5=n by omega, show n-5+3=n-2 by omega, show n-5+1=n-4 by omega] at h₁
  rw [show n-6+5=n-1 by omega, show n-6+3=n-3 by omega, show n-6+1=n-5 by omega] at h₂
  omega

open PowerSeries in
lemma gf : (PowerSeries.mk seq) * ((1 - X) * (1 + X ^ 2) * (1 - 2 * X ^ 2)) =
      X * (1 + X + X ^ 2 + X ^ 4 - 2 * X ^ 5 + 2 * X ^ 6 - 2 * X ^ 7 + X ^ 8) := by
  let F : PowerSeries ℤ := PowerSeries.mk seq
  change F * _ = _
  calc
    F * ((1-X)*(1+X^2)*(1-2*X^2)) =
        F - F*X^1 - F*X^2 + F*X^3 - (F*X^4 + F*X^4) + (F*X^5 + F*X^5) := by rw [pow_one]; ring
    _ = X^1 + X^2 + X^3 + X^5 - (X^6+X^6) + (X^7+X^7) - (X^8+X^8) + X^9 := by
      apply PowerSeries.ext
      intro n
      simp only [map_add, map_sub, coeff_X_pow, coeff_mul_X_pow', F, coeff_mk]
      by_cases hn : n < 10
      · interval_cases n <;> norm_num [seq, sel, off]
      · have hrec := seq_rec n (by omega)
        simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
          if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega),
          if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
          if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 6 by omega), if_neg (show n ≠ 7 by omega),
          if_neg (show n ≠ 8 by omega), if_neg (show n ≠ 9 by omega)]
        omega
    _ = _ := by rw [pow_one]; ring

end OMA.S_oeis_a299322

open OMA.S_oeis_a299322 in
theorem OMA.solution : type_of% @OMA.S_oeis_a299322.main := by
  constructor
  · have h : (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) = seq := funext fun n => (seq_eq n).symm
    rw [h]
    exact gf
  · intro n hn
    have hh := seq_rec n hn
    rw [seq_eq_pos n (by omega), seq_eq_pos (n-1) (by omega), seq_eq_pos (n-2) (by omega),
      seq_eq_pos (n-3) (by omega), seq_eq_pos (n-4) (by omega), seq_eq_pos (n-5) (by omega)] at hh
    exact hh
