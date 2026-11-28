import OMAStatements.S_oeis_a367408
import Mathlib

namespace OMA.A367408Proof

open OMA.S_oeis_a367408

theorem mem_used {a : ℕ → ℕ} {n x : ℕ} :
    x ∈ used a n ↔ ∃ j, (0 < j ∧ j < n) ∧ a j = x := by
  unfold used
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, Finset.mem_Ioo.mp hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, Finset.mem_Ioo.mpr hj, rfl⟩

theorem two_mul_pow (r : ℕ) : 2 ^ (r + 1) = 2 * 2 ^ r := by ring

theorem bracket : ∀ n : ℕ, 1 ≤ n → ∃ r, 2 ^ r ≤ n ∧ n < 2 ^ (r + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1
      exact ⟨0, by norm_num, by norm_num⟩
    · obtain ⟨r, hr1, hr2⟩ := ih (n / 2) (by omega) (by omega)
      have e1 : 2 ^ (r + 1) = 2 * 2 ^ r := two_mul_pow r
      have e2 : 2 ^ (r + 1 + 1) = 2 * 2 ^ (r + 1) := two_mul_pow (r + 1)
      exact ⟨r + 1, by omega, by omega⟩

theorem uniq {n s r : ℕ} (hs : 2 ^ s < n ∧ n < 2 ^ (s + 1))
    (hr : 2 ^ r < n ∧ n < 2 ^ (r + 1)) : s = r := by
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨hr1, hr2⟩ := hr
  rcases Nat.lt_trichotomy s r with h | h | h
  · have h3 : 2 ^ (s + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) h
    omega
  · exact h
  · have h3 : 2 ^ (r + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) h
    omega

theorem no_between (s r : ℕ) : ¬ (2 ^ s < 2 ^ r ∧ 2 ^ r < 2 ^ (s + 1)) := by
  rintro ⟨h1, h2⟩
  rcases Nat.lt_or_ge s r with h | h
  · have h3 : 2 ^ (s + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) h
    omega
  · have h3 : 2 ^ r ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) h
    omega

theorem card_used (a : ℕ → ℕ) (n : ℕ) : (used a n).card ≤ n - 1 := by
  unfold used
  refine Finset.card_image_le.trans ?_
  rw [Nat.card_Ioo]
  omega

/-- The counting step: if every `x` in `[1, N)` has `x` or `x * k` in `U`, and `1, 2` have both,
then `U` is large. -/
theorem count_bound (U : Finset ℕ) (N k M u : ℕ) (hk : 1 ≤ k) (hMk : M * k = N)
    (hU : U.card ≤ u) (hcov : ∀ x, 1 ≤ x → x < N → x ∈ U ∨ x * k ∈ U)
    (h1 : 1 ∈ U) (h1k : 1 * k ∈ U) (h2 : 2 ∈ U) (h2k : 2 * k ∈ U) (hN : 3 ≤ N) :
    N + 2 ≤ u + M := by
  have hM : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h
      omega
    · exact h
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = Finset.Icc 1 (N - 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ, A = T.filter (fun x => x ∈ U) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset ℕ, B = T.filter (fun x => x * k ∈ U) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Finset ℕ, C = B.image (fun x => x * k) := ⟨_, rfl⟩
  have memT : ∀ x, x ∈ T ↔ 1 ≤ x ∧ x ≤ N - 1 := by
    intro x
    rw [hT, Finset.mem_Icc]
  have memA : ∀ x, x ∈ A ↔ x ∈ T ∧ x ∈ U := by
    intro x
    rw [hA, Finset.mem_filter]
  have memB : ∀ x, x ∈ B ↔ x ∈ T ∧ x * k ∈ U := by
    intro x
    rw [hB, Finset.mem_filter]
  have hTc : T.card = N - 1 := by
    rw [hT, Nat.card_Icc]
    omega
  have hTsub : T ⊆ A ∪ B := by
    intro x hx
    have hx' := (memT x).mp hx
    rcases hcov x hx'.1 (by omega) with h | h
    · exact Finset.mem_union_left _ ((memA x).mpr ⟨hx, h⟩)
    · exact Finset.mem_union_right _ ((memB x).mpr ⟨hx, h⟩)
  have hpair : ({1, 2} : Finset ℕ) ⊆ A ∩ B := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr
        ⟨(memA 1).mpr ⟨(memT 1).mpr ⟨le_refl 1, by omega⟩, h1⟩,
          (memB 1).mpr ⟨(memT 1).mpr ⟨le_refl 1, by omega⟩, h1k⟩⟩
    · exact Finset.mem_inter.mpr
        ⟨(memA 2).mpr ⟨(memT 2).mpr ⟨by omega, by omega⟩, h2⟩,
          (memB 2).mpr ⟨(memT 2).mpr ⟨by omega, by omega⟩, h2k⟩⟩
  have hABc : 2 ≤ (A ∩ B).card := by
    have h := Finset.card_le_card hpair
    rwa [Finset.card_pair (show (1 : ℕ) ≠ 2 by norm_num)] at h
  have hCc : C.card = B.card := by
    rw [hC]
    exact Finset.card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_right hk h)
  have hACsub : A ∪ C ⊆ U := by
    intro y hy
    rcases Finset.mem_union.mp hy with h | h
    · exact ((memA y).mp h).2
    · rw [hC, Finset.mem_image] at h
      obtain ⟨x, hx, rfl⟩ := h
      exact ((memB x).mp hx).2
  have hACi : A ∩ C ⊆ (Finset.Icc 1 (M - 1)).image (fun x => x * k) := by
    intro y hy
    obtain ⟨hyA, hyC⟩ := Finset.mem_inter.mp hy
    rw [hC, Finset.mem_image] at hyC
    obtain ⟨x, hx, rfl⟩ := hyC
    have hxT := (memT x).mp ((memB x).mp hx).1
    have hyT := (memT (x * k)).mp ((memA (x * k)).mp hyA).1
    have hxM : x < M := by
      by_contra hge
      have hge' : M ≤ x := by omega
      have h3 := Nat.mul_le_mul_right k hge'
      omega
    exact Finset.mem_image.mpr ⟨x, Finset.mem_Icc.mpr ⟨hxT.1, by omega⟩, rfl⟩
  have hACic : (A ∩ C).card ≤ M - 1 := by
    refine (Finset.card_le_card hACi).trans (Finset.card_image_le.trans ?_)
    rw [Nat.card_Icc]
    omega
  have e1 := Finset.card_union_add_card_inter A B
  have e2 := Finset.card_union_add_card_inter A C
  have e3 := Finset.card_le_card hTsub
  have e4 := Finset.card_le_card hACsub
  omega

theorem pos_of_rule (a : ℕ → ℕ) (hR : Rule a) : ∀ n : ℕ, 1 ≤ n → 1 ≤ a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨r, hr1, hr2⟩ := bracket n hn
    have hpos : 0 < 2 ^ r := by positivity
    rcases Nat.eq_or_lt_of_le hr1 with h | h
    · rw [← h, hR.1 r]
      exact hpos
    · obtain ⟨m, hm, hmeq⟩ := hR.2 r n h hr2
      obtain ⟨hm0, -, -⟩ : Eligible a n (n - 2 ^ r) m := hm.1
      have hk := ih (n - 2 ^ r) (by omega) (by omega)
      rw [hmeq]
      exact Nat.mul_pos hm0 hk

/-- A term at an index that is not a power of two is never a power of two. -/
theorem pow_two_of_val (a : ℕ → ℕ) (hR : Rule a) :
    ∀ n : ℕ, 1 ≤ n → (∃ e, a n = 2 ^ e) → ∃ r, n = 2 ^ r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hpow
    obtain ⟨r, hr1, hr2⟩ := bracket n hn
    rcases Nat.eq_or_lt_of_le hr1 with hlt | hlt
    · exact ⟨r, hlt.symm⟩
    · exfalso
      obtain ⟨e, he⟩ := hpow
      have hN : 2 ^ (r + 1) = 2 * 2 ^ r := two_mul_pow r
      have hpos : 0 < 2 ^ r := by positivity
      obtain ⟨m, hm, hmeq⟩ := hR.2 r n hlt hr2
      obtain ⟨hm0, hm1, hm2⟩ : Eligible a n (n - 2 ^ r) m := hm.1
      have hle : ∀ x, Eligible a n (n - 2 ^ r) x → m ≤ x := fun x hx => hm.2 hx
      have hk1 : 1 ≤ n - 2 ^ r := by omega
      have hkn : n - 2 ^ r < n := by omega
      have hk2 : n - 2 ^ r < 2 ^ r := by omega
      have hmd : m ∣ 2 ^ e := ⟨a (n - 2 ^ r), by rw [← he, hmeq]⟩
      have hkd : a (n - 2 ^ r) ∣ 2 ^ e := ⟨m, by rw [← he, hmeq]; exact Nat.mul_comm _ _⟩
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hmd
      obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hkd
      obtain ⟨t', ht'⟩ := ih (n - 2 ^ r) hkn hk1 ⟨t, ht⟩
      have hak : a (n - 2 ^ r) = n - 2 ^ r := by
        rw [ht']
        exact hR.1 t'
      have hjr : r + 1 ≤ j := by
        by_contra hcon
        have hjr' : j ≤ r := by omega
        have hle2 : 2 ^ j ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hjr'
        have hpj : 0 < 2 ^ j := by positivity
        apply hm1
        rw [mem_used]
        exact ⟨2 ^ j, ⟨hpj, by omega⟩, by rw [hR.1 j, hj]⟩
      have hmbig : 2 ^ (r + 1) ≤ m := by
        rw [hj]
        exact Nat.pow_le_pow_right (by norm_num) hjr
      have hcov : ∀ x, 1 ≤ x → x < 2 ^ (r + 1) →
          x ∈ used a n ∨ x * (n - 2 ^ r) ∈ used a n := by
        intro x hx1 hx2
        by_contra hcon
        obtain ⟨hc1, hc2⟩ := not_or.mp hcon
        have hel : Eligible a n (n - 2 ^ r) x := ⟨hx1, hc1, by rw [hak]; exact hc2⟩
        have h3 := hle x hel
        omega
      have ha1 : a 1 = 1 := by simpa using hR.1 0
      have hcard := card_used a n
      rcases Nat.eq_or_lt_of_le hk1 with hk | hk
      · have hsub : Finset.Icc 1 (2 ^ (r + 1) - 1) ⊆ used a n := by
          intro x hx
          rw [Finset.mem_Icc] at hx
          rcases hcov x hx.1 (by omega) with h' | h'
          · exact h'
          · rw [← hk, Nat.mul_one] at h'
            exact h'
        have hc := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hc
        omega
      · have ha2 : a 2 = 2 := by simpa using hR.1 1
        have htr : t' ≤ r := by
          by_contra hcon
          have h3 : 2 ^ (r + 1) ≤ 2 ^ t' := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        obtain ⟨c, hc⟩ := pow_dvd_pow 2 htr
        have ha2k : a (2 * (n - 2 ^ r)) = 2 * (n - 2 ^ r) := by
          have h3 := hR.1 (t' + 1)
          rw [two_mul_pow t', ← ht'] at h3
          exact h3
        have hfin := count_bound (used a n) (2 ^ (r + 1)) (n - 2 ^ r) (2 * c) (n - 1)
          hk1 (by rw [ht', hN, hc]; ring) hcard hcov
          (mem_used.mpr ⟨1, ⟨by omega, by omega⟩, ha1⟩)
          (mem_used.mpr ⟨n - 2 ^ r, ⟨by omega, hkn⟩, by rw [hak, Nat.one_mul]⟩)
          (mem_used.mpr ⟨2, ⟨by omega, by omega⟩, ha2⟩)
          (mem_used.mpr ⟨2 * (n - 2 ^ r), ⟨by omega, by omega⟩, ha2k⟩)
          (by omega)
        have hc0 : 1 ≤ c := by
          rcases Nat.eq_zero_or_pos c with h0 | h0
          · rw [h0] at hc
            omega
          · exact h0
        obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        obtain ⟨K', hK'⟩ : ∃ K', 2 ^ t' = K' + 2 := ⟨2 ^ t' - 2, by omega⟩
        have hprod : 2 ^ r = K' * c' + K' + 2 * c' + 2 := by
          rw [hc, hK']
          ring
        have h4 := Nat.zero_le (K' * c')
        omega

theorem inj_lt (a : ℕ → ℕ) (hR : Rule a) : ∀ i j : ℕ, 1 ≤ i → i < j → a i ≠ a j := by
  intro i j hi hij heq
  obtain ⟨r, hr1, hr2⟩ := bracket j (by omega)
  rcases Nat.eq_or_lt_of_le hr1 with h | h
  · have haj : a j = 2 ^ r := by
      rw [← h]
      exact hR.1 r
    obtain ⟨s, hs⟩ := pow_two_of_val a hR i hi ⟨r, by rw [heq, haj]⟩
    have hai : a (2 ^ s) = 2 ^ s := hR.1 s
    rw [← hs] at hai
    omega
  · obtain ⟨m, hm, hmeq⟩ := hR.2 r j h hr2
    obtain ⟨hm0, hm1, hm2⟩ : Eligible a j (j - 2 ^ r) m := hm.1
    apply hm2
    rw [mem_used]
    exact ⟨i, ⟨by omega, hij⟩, by rw [heq, hmeq]⟩

theorem bij_of_rule (a : ℕ → ℕ) (hR : Rule a) : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  refine ⟨fun n hn => pos_of_rule a hR n hn, ?_, ?_⟩
  · intro i hi j hj heq
    have hi' : 1 ≤ i := hi
    have hj' : 1 ≤ j := hj
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd heq (inj_lt a hR i j hi' h)
    · exact h
    · exact absurd heq.symm (inj_lt a hR j i hj' h)
  · intro v hv
    have hv' : 1 ≤ v := hv
    by_contra hcon
    have hno : ∀ n, 1 ≤ n → a n ≠ v := fun n hn h => hcon ⟨n, hn, h⟩
    have ha1 : a 1 = 1 := by simpa using hR.1 0
    have hsmall : ∀ r, 1 ≤ r → 1 ≤ a (2 ^ r + 1) ∧ a (2 ^ r + 1) ≤ v := by
      intro r hr
      have hpos : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
      have hN : 2 ^ (r + 1) = 2 * 2 ^ r := two_mul_pow r
      obtain ⟨m, hm, hmeq⟩ := hR.2 r (2 ^ r + 1) (by omega) (by omega)
      have hk : 2 ^ r + 1 - 2 ^ r = 1 := by omega
      rw [hk, ha1, Nat.mul_one] at hmeq
      rw [hk] at hm
      have hel : Eligible a (2 ^ r + 1) 1 v := by
        refine ⟨hv', ?_, ?_⟩
        · intro hmem
          obtain ⟨j, ⟨hj0, _⟩, hj⟩ := mem_used.mp hmem
          exact hno j hj0 hj
        · intro hmem
          rw [ha1, Nat.mul_one] at hmem
          obtain ⟨j, ⟨hj0, _⟩, hj⟩ := mem_used.mp hmem
          exact hno j hj0 hj
      have hmv : m ≤ v := hm.2 hel
      refine ⟨pos_of_rule a hR _ (by omega), ?_⟩
      rw [hmeq]
      exact hmv
    obtain ⟨x, hx, y, hy, hxy, hfxy⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := Finset.Icc 1 (v + 1)) (t := Finset.Icc 1 v) (f := fun r => a (2 ^ r + 1))
        (by rw [Nat.card_Icc, Nat.card_Icc]; omega)
        (fun r hr => Finset.mem_Icc.mpr (hsmall r (Finset.mem_Icc.mp hr).1))
    have hfxy' : a (2 ^ x + 1) = a (2 ^ y + 1) := hfxy
    have hxy' : 2 ^ x + 1 = 2 ^ y + 1 := by
      rcases Nat.lt_trichotomy (2 ^ x + 1) (2 ^ y + 1) with h | h | h
      · exact absurd hfxy' (inj_lt a hR _ _ (Nat.le_add_left 1 _) h)
      · exact h
      · exact absurd hfxy'.symm (inj_lt a hR _ _ (Nat.le_add_left 1 _) h)
    have h2 : 2 ^ x = 2 ^ y := by omega
    exact hxy (Nat.pow_right_injective (le_refl 2) h2)

/-! Existence: the rule defines a sequence by strong recursion. -/

def Sset (n : ℕ) (g : ∀ j, j < n → ℕ) (c : ℕ) : Set ℕ :=
  {x | 0 < x ∧ (∀ j (hj : j < n), 0 < j → g j hj ≠ x) ∧
    ∀ j (hj : j < n), 0 < j → g j hj ≠ x * c}

def pick (n : ℕ) (g : ∀ j, j < n → ℕ) (i : ℕ) : ℕ := if h : i < n then g i h else 0

open Classical in
noncomputable def F (n : ℕ) (g : ∀ j, j < n → ℕ) : ℕ :=
  if hp : ∃ r, 2 ^ r < n ∧ n < 2 ^ (r + 1) then
    sInf (Sset n g (pick n g (n - 2 ^ Classical.choose hp))) *
      pick n g (n - 2 ^ Classical.choose hp)
  else n

noncomputable def A : ℕ → ℕ := WellFounded.fix (C := fun _ => ℕ) wellFounded_lt F

theorem A_eq (n : ℕ) : A n = F n (fun j _ => A j) := WellFounded.fix_eq _ _ _

theorem A_pow (r : ℕ) : A (2 ^ r) = 2 ^ r := by
  rw [A_eq (2 ^ r), F, dif_neg]
  rintro ⟨s, hs⟩
  exact no_between s r hs

theorem A_mid {r n : ℕ} (h1 : 2 ^ r < n) (h2 : n < 2 ^ (r + 1)) :
    A n = sInf (Sset n (fun j _ => A j) (A (n - 2 ^ r))) * A (n - 2 ^ r) := by
  have hp : ∃ s, 2 ^ s < n ∧ n < 2 ^ (s + 1) := ⟨r, h1, h2⟩
  have hch : Classical.choose hp = r := uniq (Classical.choose_spec hp) ⟨h1, h2⟩
  have hlt : n - 2 ^ r < n := by
    have hpos : 0 < 2 ^ r := by positivity
    omega
  have hpk : pick n (fun j _ => A j) (n - 2 ^ r) = A (n - 2 ^ r) := by
    unfold pick
    rw [dif_pos hlt]
  rw [A_eq n, F, dif_pos hp, hch, hpk]

theorem mem_Sset {n k x : ℕ} :
    x ∈ Sset n (fun j _ => A j) (A k) ↔ Eligible A n k x := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, ?_, ?_⟩
    · intro hmem
      obtain ⟨j, ⟨hj0, hjn⟩, hj⟩ := mem_used.mp hmem
      exact h1 j hjn hj0 hj
    · intro hmem
      obtain ⟨j, ⟨hj0, hjn⟩, hj⟩ := mem_used.mp hmem
      exact h2 j hjn hj0 hj
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, ?_, ?_⟩
    · intro j hjn hj0 hj
      exact h1 (mem_used.mpr ⟨j, ⟨hj0, hjn⟩, hj⟩)
    · intro j hjn hj0 hj
      exact h2 (mem_used.mpr ⟨j, ⟨hj0, hjn⟩, hj⟩)

theorem Sset_nonempty {n k : ℕ} (hk : 1 ≤ A k) :
    (Sset n (fun j _ => A j) (A k)).Nonempty := by
  refine ⟨(∑ j ∈ Finset.range n, A j) + 1, mem_Sset.mpr ⟨by omega, ?_, ?_⟩⟩
  · intro hmem
    obtain ⟨j, ⟨_, hjn⟩, hj⟩ := mem_used.mp hmem
    have h1 := Finset.single_le_sum (f := A) (fun i _ => Nat.zero_le (A i))
      (Finset.mem_range.mpr hjn)
    omega
  · intro hmem
    obtain ⟨j, ⟨_, hjn⟩, hj⟩ := mem_used.mp hmem
    have h1 := Finset.single_le_sum (f := A) (fun i _ => Nat.zero_le (A i))
      (Finset.mem_range.mpr hjn)
    have h2 := Nat.mul_le_mul_left ((∑ j ∈ Finset.range n, A j) + 1) hk
    omega

theorem A_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨r, hr1, hr2⟩ := bracket n hn
    have hpos : 0 < 2 ^ r := by positivity
    rcases Nat.eq_or_lt_of_le hr1 with h | h
    · rw [← h, A_pow r]
      exact hpos
    · have hk := ih (n - 2 ^ r) (by omega) (by omega)
      rw [A_mid h hr2]
      have hmem := Nat.sInf_mem (Sset_nonempty (n := n) hk)
      exact Nat.mul_pos hmem.1 hk

theorem rule_A : Rule A := by
  refine ⟨A_pow, ?_⟩
  intro r n h1 h2
  have hpos : 0 < 2 ^ r := by positivity
  have hk : 1 ≤ A (n - 2 ^ r) := A_pos _ (by omega)
  have hne := Sset_nonempty (n := n) hk
  exact ⟨sInf (Sset n (fun j _ => A j) (A (n - 2 ^ r))),
    ⟨mem_Sset.mp (Nat.sInf_mem hne),
      fun x hx => Nat.sInf_le (mem_Sset.mpr (show Eligible A n (n - 2 ^ r) x from hx))⟩,
    A_mid h1 h2⟩

end OMA.A367408Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a367408.main :=
  ⟨⟨OMA.A367408Proof.A, OMA.A367408Proof.rule_A⟩,
    fun a hR => OMA.A367408Proof.bij_of_rule a hR⟩
