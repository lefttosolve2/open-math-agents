import OMAStatements.S_mo_436350
import Mathlib

namespace Mo436350Proof

open OMA.S_mo_436350

lemma combine_eq_mod (N : ℕ) (hN : 0 < N) :
    ∀ L : List ℕ, (∀ a ∈ L, a < N) → combine N L = L.sum % N
  | [], _ => by simp [combine]
  | a :: t, hL => by
    have ha : a < N := hL a (by simp)
    have ht : combine N t = t.sum % N := combine_eq_mod N hN t (fun x hx => hL x (by simp [hx]))
    have hbmod : combine N t < N := by rw [ht]; exact Nat.mod_lt _ hN
    dsimp only [combine]
    split_ifs with hle
    · have h1 : (a + combine N t) % N = a + combine N t - N := by
        rw [← Nat.mod_eq_of_lt (by omega : a + combine N t - N < N)]
        have h2 : a + combine N t = (a + combine N t - N) + N := by omega
        conv_lhs => rw [h2]
        rw [Nat.add_mod_right]
      rw [← h1, ht, List.sum_cons, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    · have h1 : (a + combine N t) % N = a + combine N t := Nat.mod_eq_of_lt (by omega)
      rw [← h1, ht, List.sum_cons, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

lemma modEq_list_prod {α : Type*} {p : α → ℕ} {a b : ℕ} :
    ∀ l : List α, l.Pairwise (fun i j => (p i).Coprime (p j)) →
      (∀ i ∈ l, a ≡ b [MOD p i]) → a ≡ b [MOD (l.map p).prod]
  | [], _, _ => by simp [Nat.ModEq, Nat.mod_one]
  | x :: xs, hpw, hmod => by
    rw [List.pairwise_cons] at hpw
    rw [List.map_cons, List.prod_cons]
    have hhead : a ≡ b [MOD p x] := hmod x (by simp)
    have htail : a ≡ b [MOD (xs.map p).prod] :=
      modEq_list_prod xs hpw.2 (fun i hi => hmod i (by simp [hi]))
    have hcop : (p x).Coprime (xs.map p).prod := by
      refine Nat.coprime_list_prod_right_iff.mpr fun m hm => ?_
      rcases List.mem_map.mp hm with ⟨y, hy, rfl⟩
      exact hpw.1 y hy
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hhead, htail⟩

lemma odd_list_prod : ∀ l : List ℕ, (∀ m ∈ l, Odd m) → Odd l.prod
  | [], _ => ⟨0, by simp⟩
  | a :: t, h => (h a (by simp)).mul (odd_list_prod t fun m hm => h m (by simp [hm]))

lemma lookup_lt_prod {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, p i ≠ 0)
    (hc : (List.finRange k).Pairwise (fun i j => (p i).Coprime (p j)))
    (i : Fin k) (r : ℕ) :
    lookup p hp hc i r < (List.ofFn p).prod := by
  have heq : (List.ofFn p).prod = ((List.finRange k).map p).prod := by
    rw [List.ofFn_eq_map]
  rw [heq]
  exact Nat.chineseRemainderOfList_lt_prod _ _ _ hc (fun j _ => hp j)

lemma lookup_modEq {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, p i ≠ 0)
    (hc : (List.finRange k).Pairwise (fun i j => (p i).Coprime (p j)))
    (i j : Fin k) (r : ℕ) :
    lookup p hp hc i r ≡ (if j = i then r else 0) [MOD p j] :=
  (Nat.chineseRemainderOfList (fun m => if m = i then r else 0) p (List.finRange k) hc).2 j
    (List.mem_finRange j)

lemma proof_main (k : ℕ) (p : Fin k → ℕ) (hp : ∀ i, p i ≠ 0)
    (hc : (List.finRange k).Pairwise (fun i j => (p i).Coprime (p j)))
    (hodd : ∀ i, (p i).Prime ∧ Odd (p i))
    (z : ℕ) (_hz0 : 0 < z) (hzN : z < (List.ofFn p).prod) :
    combine (List.ofFn p).prod (List.ofFn (fun i => lookup p hp hc i (z % p i))) <
      ((List.ofFn p).prod + 1) / 2 ↔ 2 * z < (List.ofFn p).prod := by
  set N := (List.ofFn p).prod
  have hN_pos : 0 < N := lt_trans _hz0 hzN
  have hL_lt : ∀ a ∈ List.ofFn (fun i => lookup p hp hc i (z % p i)), a < N := by
    intro a ha
    rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
    exact lookup_lt_prod p hp hc i (z % p i)
  have hcomb : combine N (List.ofFn (fun i => lookup p hp hc i (z % p i))) =
      (∑ i : Fin k, lookup p hp hc i (z % p i)) % N := by
    rw [combine_eq_mod N hN_pos _ hL_lt, List.sum_ofFn]
  have hsum_mod : ∀ j : Fin k,
      (∑ i : Fin k, lookup p hp hc i (z % p i)) ≡ z [MOD p j] := by
    intro j
    have h1 : (∑ i : Fin k, lookup p hp hc i (z % p i)) ≡
        (∑ i : Fin k, if j = i then z % p i else 0) [MOD p j] := by
      have hgen : ∀ s : Finset (Fin k),
          (∑ i ∈ s, lookup p hp hc i (z % p i)) ≡
          (∑ i ∈ s, if j = i then z % p i else 0) [MOD p j] := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [Nat.ModEq]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (lookup_modEq p hp hc a j (z % p a)).add ih
      exact hgen Finset.univ
    have h2 : (∑ i : Fin k, if j = i then z % p i else 0) = z % p j := by
      rw [Finset.sum_ite_eq Finset.univ j (fun i => z % p i)]
      simp
    rw [h2] at h1
    exact h1.trans (Nat.mod_modEq z (p j))
  have hmodN : (∑ i : Fin k, lookup p hp hc i (z % p i)) ≡ z [MOD N] := by
    have heq : N = ((List.finRange k).map p).prod := by
      dsimp only [N]; rw [List.ofFn_eq_map]
    rw [heq]
    exact modEq_list_prod (List.finRange k) hc (fun j _ => hsum_mod j)
  have hcomb_eq : combine N (List.ofFn (fun i => lookup p hp hc i (z % p i))) = z := by
    rw [hcomb]
    have h1 : (∑ i : Fin k, lookup p hp hc i (z % p i)) % N = z % N := hmodN
    rw [h1, Nat.mod_eq_of_lt hzN]
  rw [hcomb_eq]
  have hN_odd : Odd N := by
    refine odd_list_prod (List.ofFn p) fun m hm => ?_
    rcases List.mem_ofFn.mp hm with ⟨i, rfl⟩
    exact (hodd i).2
  obtain ⟨m, hm⟩ := hN_odd
  omega

end Mo436350Proof

theorem OMA.solution : type_of% @OMA.S_mo_436350.main :=
  fun k p hp hc hodd z hz0 hzN => Mo436350Proof.proof_main k p hp hc hodd z hz0 hzN
