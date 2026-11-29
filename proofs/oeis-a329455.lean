import OMAStatements.S_oeis_a329455
import Mathlib

namespace OMA

open OMA.S_oeis_a329455

def a329455_cres (m : ℕ) : ℕ :=
  if m % 4 = 0 then 0 else if m % 4 = 1 then 4 else if m % 4 = 2 then 5 else 3

theorem a329455_cres_spec (m : ℕ) :
    (m % 4 = 0 ∧ a329455_cres m = 0) ∨ (m % 4 = 1 ∧ a329455_cres m = 4) ∨
    (m % 4 = 2 ∧ a329455_cres m = 5) ∨ (m % 4 = 3 ∧ a329455_cres m = 3) := by
  unfold a329455_cres
  split_ifs <;> omega

def a329455_P (x y c : ℕ) (p : ℕ) : Prop := p.Prime ∧ x + y < p ∧ p % 6 = (x + c) % 6

noncomputable def a329455_pair : ℕ → ℕ × ℕ
  | 0 => (6, 10)
  | m + 1 =>
    ((a329455_pair m).2,
      Classical.epsilon (a329455_P (a329455_pair m).1 (a329455_pair m).2 (a329455_cres (m + 2)))
        - (a329455_pair m).1)

noncomputable def a329455_A (m : ℕ) : ℕ := (a329455_pair m).1

noncomputable def a329455_eps (m : ℕ) : ℕ :=
  Classical.epsilon (a329455_P (a329455_A m) (a329455_A (m + 1)) (a329455_cres (m + 2)))

theorem a329455_A_two (m : ℕ) : a329455_A (m + 2) = a329455_eps m - a329455_A m := rfl

theorem a329455_exists_prime (x y c : ℕ) (h : (x + c) % 6 = 1 ∨ (x + c) % 6 = 5) :
    ∃ p, a329455_P x y c p := by
  have hu : IsUnit (((x + c : ℕ)) : ZMod 6) := by
    rw [ZMod.isUnit_iff_coprime]
    unfold Nat.Coprime
    rw [Nat.gcd_comm, Nat.gcd_rec]
    rcases h with h | h <;> rw [h] <;> norm_num
  obtain ⟨p, hp1, hp2, hp3⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (x + y)
  exact ⟨p, hp2, hp1, (ZMod.natCast_eq_natCast_iff' p (x + c) 6).1 hp3⟩

theorem a329455_step (m : ℕ) (h : a329455_A m % 6 = a329455_cres m) :
    (a329455_eps m).Prime ∧ a329455_A m + a329455_A (m + 1) < a329455_eps m ∧
      a329455_eps m % 6 = (a329455_A m + a329455_cres (m + 2)) % 6 := by
  have hex : ∃ p, a329455_P (a329455_A m) (a329455_A (m + 1)) (a329455_cres (m + 2)) p := by
    apply a329455_exists_prime
    rcases a329455_cres_spec m with ⟨hm, hc⟩ | ⟨hm, hc⟩ | ⟨hm, hc⟩ | ⟨hm, hc⟩ <;>
    rcases a329455_cres_spec (m + 2) with ⟨hm', hc'⟩ | ⟨hm', hc'⟩ | ⟨hm', hc'⟩ | ⟨hm', hc'⟩ <;>
    omega
  exact Classical.epsilon_spec hex

theorem a329455_inv (m : ℕ) :
    a329455_A m % 6 = a329455_cres m ∧ a329455_A (m + 1) % 6 = a329455_cres (m + 1) ∧
      a329455_A m < a329455_A (m + 1) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [a329455_A, a329455_pair, a329455_cres]
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨hp, hgt, hmod⟩ := a329455_step m h1
    have hA2 := a329455_A_two m
    have hc := a329455_cres_spec (m + 2)
    show a329455_A (m + 1) % 6 = a329455_cres (m + 1) ∧
      a329455_A (m + 2) % 6 = a329455_cres (m + 2) ∧ a329455_A (m + 1) < a329455_A (m + 2)
    refine ⟨h2, ?_, ?_⟩
    · rw [hA2]; omega
    · rw [hA2]; omega

theorem a329455_prime2 (m : ℕ) : (a329455_A m + a329455_A (m + 2)).Prime := by
  obtain ⟨hp, hgt, hmod⟩ := a329455_step m (a329455_inv m).1
  rw [a329455_A_two m, Nat.add_sub_cancel' (by omega)]
  exact hp

theorem a329455_mono : StrictMono a329455_A :=
  strictMono_nat_of_lt_succ (fun m => (a329455_inv m).2.2)

theorem a329455_ge6 (m : ℕ) : 6 ≤ a329455_A m := by
  have h0 : a329455_A 0 = 6 := rfl
  rw [← h0]
  exact a329455_mono.monotone (Nat.zero_le m)

theorem a329455_np (x : ℕ) (hx : 6 ≤ x)
    (h : x % 6 = 0 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4) : ¬ x.Prime := by
  intro hp
  rcases h with h | h | h | h
  · have := hp.eq_one_or_self_of_dvd 2 (by omega); omega
  · have := hp.eq_one_or_self_of_dvd 2 (by omega); omega
  · have := hp.eq_one_or_self_of_dvd 3 (by omega); omega
  · have := hp.eq_one_or_self_of_dvd 2 (by omega); omega

theorem a329455_npd (m d : ℕ) (hd : d = 1 ∨ d = 3 ∨ d = 4) :
    ¬ (a329455_A m + a329455_A (m + d)).Prime := by
  apply a329455_np
  · have := a329455_ge6 m; omega
  · have h1 := (a329455_inv m).1
    have h2 := (a329455_inv (m + d)).1
    rcases a329455_cres_spec m with ⟨hm, hc⟩ | ⟨hm, hc⟩ | ⟨hm, hc⟩ | ⟨hm, hc⟩ <;>
    rcases a329455_cres_spec (m + d) with ⟨hm', hc'⟩ | ⟨hm', hc'⟩ | ⟨hm', hc'⟩ | ⟨hm', hc'⟩ <;>
    omega

theorem a329455_count (n : ℕ) : primePairCount a329455_A n = 3 := by
  unfold primePairCount
  have key : ∀ p ∈ Finset.range 5 ×ˢ Finset.range 5,
      (p.1 < p.2 ∧ Nat.Prime (a329455_A (n + p.1) + a329455_A (n + p.2))) ↔ p.2 = p.1 + 2 := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    constructor
    · rintro ⟨hlt, hpr⟩
      obtain ⟨d, hd⟩ : ∃ d, p.2 = p.1 + d := ⟨p.2 - p.1, by omega⟩
      rw [hd, ← add_assoc] at hpr
      have hd4 : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
      rcases hd4 with h | h | h | h
      · exact absurd hpr (a329455_npd _ d (by omega))
      · omega
      · exact absurd hpr (a329455_npd _ d (by omega))
      · exact absurd hpr (a329455_npd _ d (by omega))
    · intro h
      refine ⟨by omega, ?_⟩
      rw [h, ← add_assoc]
      exact a329455_prime2 _
  rw [Finset.filter_congr key]
  decide

theorem a329455_adm : IsAdmissible a329455_A :=
  ⟨a329455_mono.injective, a329455_count⟩

theorem a329455_step_exists (k : ℕ) (b : ℕ → ℕ) (hb : IsAdmissible b) :
    ∃ c, IsAdmissible c ∧ (∀ i < k, c i = b i) ∧
      ∀ d, IsAdmissible d → (∀ i < k, d i = b i) → c k ≤ d k := by
  have hne : ({v | ∃ c, IsAdmissible c ∧ (∀ i < k, c i = b i) ∧ c k = v} : Set ℕ).Nonempty :=
    ⟨b k, b, hb, fun _ _ => rfl, rfl⟩
  obtain ⟨c, hc, hci, hck⟩ := Nat.sInf_mem hne
  refine ⟨c, hc, hci, fun d hd hdi => ?_⟩
  rw [hck]
  exact Nat.sInf_le ⟨d, hd, hdi, rfl⟩

noncomputable def a329455_chain (b0 : ℕ → ℕ) (h0 : IsAdmissible b0) :
    ℕ → {c : ℕ → ℕ // IsAdmissible c}
  | 0 => ⟨b0, h0⟩
  | k + 1 =>
    ⟨Classical.choose
        (a329455_step_exists k (a329455_chain b0 h0 k).1 (a329455_chain b0 h0 k).2),
     (Classical.choose_spec
        (a329455_step_exists k (a329455_chain b0 h0 k).1 (a329455_chain b0 h0 k).2)).1⟩

theorem a329455_chain_agree (b0 : ℕ → ℕ) (h0 : IsAdmissible b0) (k : ℕ) :
    ∀ i < k, (a329455_chain b0 h0 (k + 1)).1 i = (a329455_chain b0 h0 k).1 i :=
  (Classical.choose_spec
    (a329455_step_exists k (a329455_chain b0 h0 k).1 (a329455_chain b0 h0 k).2)).2.1

theorem a329455_chain_min (b0 : ℕ → ℕ) (h0 : IsAdmissible b0) (k : ℕ) :
    ∀ d, IsAdmissible d → (∀ i < k, d i = (a329455_chain b0 h0 k).1 i) →
      (a329455_chain b0 h0 (k + 1)).1 k ≤ d k :=
  (Classical.choose_spec
    (a329455_step_exists k (a329455_chain b0 h0 k).1 (a329455_chain b0 h0 k).2)).2.2

theorem a329455_chain_stable (b0 : ℕ → ℕ) (h0 : IsAdmissible b0) (i : ℕ) :
    ∀ j, i < j → (a329455_chain b0 h0 j).1 i = (a329455_chain b0 h0 (i + 1)).1 i := by
  intro j hij
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
    · rw [a329455_chain_agree b0 h0 j i h, ih h]
    · subst h; rfl

noncomputable def a329455_lim (b0 : ℕ → ℕ) (h0 : IsAdmissible b0) (i : ℕ) : ℕ :=
  (a329455_chain b0 h0 (i + 1)).1 i

theorem a329455_lim_eq (b0 : ℕ → ℕ) (h0 : IsAdmissible b0) (N i : ℕ) (h : i < N) :
    a329455_lim b0 h0 i = (a329455_chain b0 h0 N).1 i :=
  (a329455_chain_stable b0 h0 i N h).symm

theorem a329455_lim_adm (b0 : ℕ → ℕ) (h0 : IsAdmissible b0) :
    IsAdmissible (a329455_lim b0 h0) := by
  constructor
  · intro i j hij
    have hi := a329455_lim_eq b0 h0 (i + j + 1) i (by omega)
    have hj := a329455_lim_eq b0 h0 (i + j + 1) j (by omega)
    exact (a329455_chain b0 h0 (i + j + 1)).2.1 (by rw [← hi, ← hj]; exact hij)
  · intro n
    have h := (a329455_chain b0 h0 (n + 5)).2.2 n
    rw [← h]
    unfold primePairCount
    congr 1
    apply Finset.filter_congr
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    rw [a329455_lim_eq b0 h0 (n + 5) (n + p.1) (by omega),
      a329455_lim_eq b0 h0 (n + 5) (n + p.2) (by omega)]

theorem a329455_lim_min (b0 : ℕ → ℕ) (h0 : IsAdmissible b0) (b : ℕ → ℕ)
    (hb : IsAdmissible b) (hne : b ≠ a329455_lim b0 h0) :
    ∃ k, (∀ i < k, a329455_lim b0 h0 i = b i) ∧ a329455_lim b0 h0 k < b k := by
  classical
  have hex : ∃ k, a329455_lim b0 h0 k ≠ b k := by
    by_contra hcon
    push_neg at hcon
    exact hne (funext fun k => (hcon k).symm)
  have hk : a329455_lim b0 h0 (Nat.find hex) ≠ b (Nat.find hex) := Nat.find_spec hex
  have hlt : ∀ i < Nat.find hex, a329455_lim b0 h0 i = b i := by
    intro i hi
    have := Nat.find_min hex hi
    push_neg at this
    exact this
  refine ⟨Nat.find hex, hlt, ?_⟩
  have hle : a329455_lim b0 h0 (Nat.find hex) ≤ b (Nat.find hex) := by
    apply a329455_chain_min b0 h0 (Nat.find hex) b hb
    intro i hi
    rw [← hlt i hi]
    exact a329455_lim_eq b0 h0 (Nat.find hex) i hi
  omega

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a329455.main := by
  exact ⟨OMA.a329455_lim OMA.a329455_A OMA.a329455_adm,
    OMA.a329455_lim_adm _ _, fun b hb hne => OMA.a329455_lim_min _ _ b hb hne⟩
