import OMAStatements.S_mo_326224

/-!
Source: https://mathoverflow.net/questions/326224 (Joseph Van Name).
Proof: @Midvoy.

A midpoint at level b+1 projects to the top element of every lower level.
If i and ii first hit at levels a+1 and b+1, then b must exceed a.
At level a+1, ii is therefore the top element, so (ii)i equals i.
A first hit of iii would also have to be above a, making its projection
at level a+1 the top element instead of the midpoint.
-/

namespace OMA.S_mo_326224

theorem coherentMul (S : Tables) {x y : ℕ → ℕ} (hx : Coherent x) (hy : Coherent y) :
    Coherent (fun n => S.mul n (x n) (y n)) := by
  refine ⟨fun n => S.bound n _ _ (hx.1 n) (hy.1 n), ?_⟩
  intro m n hmn
  rw [S.project m n _ _ hmn (hx.1 n) (hy.1 n), hx.2 m n hmn, hy.2 m n hmn]

theorem belowMidpoint {x : ℕ → ℕ} (hx : Coherent x) {a b : ℕ} (hab : a < b)
    (hb : x (b + 1) = 2 ^ b) : x (a + 1) = 0 := by
  rw [← hx.2 (a + 1) (b + 1) (by omega), hb]
  exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hab)

theorem laterPrefix {x : ℕ → ℕ} (hx : Coherent x) {a b : ℕ} (ha : x (a + 1) = 2 ^ a)
    (hp : label (b + 1) (x (b + 1)) < 2 ^ b) : a < b := by
  rcases lt_trichotomy a b with h | h | h
  · exact h
  · subst b
    simp [label, ha] at hp
  · rw [belowMidpoint hx h ha] at hp
    change 2 ^ (b + 1) < 2 ^ b at hp
    rw [pow_succ] at hp
    omega

theorem threeWords {ι : Type} (S : Tables) (x : ι → ℕ → ℕ) (i : ι) (hx : Coherent (x i)) :
    ¬ (FirstHit S x i [] ∧ FirstHit S x i [i] ∧ FirstHit S x i [i, i]) := by
  rintro ⟨⟨a, ha, _⟩, ⟨b, hb, hbp⟩, ⟨c, hc, hcp⟩⟩
  change x i (a + 1) = 2 ^ a at ha
  have hab := laterPrefix hx ha (hbp 0 (by simp))
  have hac := laterPrefix hx ha (hcp 0 (by simp))
  let xx := fun n => S.mul n (x i n) (x i n)
  have hxx : Coherent xx := coherentMul S hx hx
  have h0 : xx (a + 1) = 0 := belowMidpoint hxx hab hb
  have h3 : S.mul (a + 1) (xx (a + 1)) (x i (a + 1)) = 0 :=
    belowMidpoint (coherentMul S hxx hx) hac hc
  rw [h0, S.leftTop _ _ (hx.1 _), ha] at h3
  exact (pow_ne_zero a (by decide : (2 : ℕ) ≠ 0)) h3

theorem noExample (extra : ∀ k d : ℕ, Tables → (Fin (k + 1) → ℕ → ℕ) →
    (Fin (k + 1) → Mat d) → (Fin (k + 1) → ℕ) → Prop) : ¬ Example extra := by
  rintro ⟨k, d, S, x, A, c, hx, h, _⟩
  let i : Fin (k + 1) := 0
  exact threeWords S x i (hx i) ⟨h i [], h i [i], h i [i, i]⟩

theorem emptyCriticalFiber (k d : ℕ) (c : Fin k → ℕ) (A : Fin k → Mat d) :
    ∃ a : ℕ, ¬ IsUnit (∑ i ∈ Finset.univ.filter (fun i => c i = a), A i) := by
  classical
  let top := Finset.univ.sup c
  refine ⟨top + 1, ?_⟩
  have empty : Finset.univ.filter (fun i => c i = top + 1) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have heq := (Finset.mem_filter.mp hi).2
    have hle : c i ≤ top := Finset.le_sup (Finset.mem_univ i)
    omega
  simp [empty]

theorem runOnes (S : Tables) (n r a : ℕ) (ha : a < 2 ^ n) :
    (List.replicate r ()).foldl (fun v (_ : Unit) => S.mul n v (1 % 2 ^ n)) a =
      (a + r) % 2 ^ n := by
  induction r generalizing a with
  | zero => simp [Nat.mod_eq_of_lt ha]
  | succ r ih =>
    rw [List.replicate_succ, List.foldl_cons, S.successor n a ha, ih _ (Nat.mod_lt _ (by positivity))]
    rw [Nat.mod_add_mod]
    congr 1
    omega

theorem wordOnes (S : Tables) (n r : ℕ) :
    word S (fun (_ : Unit) l => 1 % 2 ^ l) () (List.replicate r ()) n =
      (r + 1) % 2 ^ n := by
  unfold word
  rw [runOnes S n r _ (Nat.mod_lt _ (by positivity)), Nat.mod_add_mod, Nat.add_comm 1 r]

theorem firstHitOnes (S : Tables) (r : ℕ) :
    FirstHit S (fun (_ : Unit) l => 1 % 2 ^ l) () (List.replicate r ()) ↔
      ∃ n : ℕ, r + 1 = 2 ^ n := by
  constructor
  · rintro ⟨n, hmid, hp⟩
    refine ⟨n, ?_⟩
    rw [wordOnes] at hmid
    have pos : 0 < (2 : ℕ) ^ n := by positivity
    have dbl : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ _ _
    by_contra! hne
    have big : 2 ^ n < r + 1 := by
      by_contra! h
      rw [Nat.mod_eq_of_lt (by omega)] at hmid
      exact hne hmid
    have hr : 2 ^ n - 1 < r := by omega
    have hp' := hp (2 ^ n - 1) (by simpa using hr)
    rw [List.take_replicate, min_eq_left (by omega), wordOnes] at hp'
    have heq : 2 ^ n - 1 + 1 = 2 ^ n := by omega
    simp [heq, Nat.mod_eq_of_lt (show 2 ^ n < 2 ^ (n + 1) by omega), label] at hp'
  · rintro ⟨n, hn⟩
    have pos : 0 < (2 : ℕ) ^ n := by positivity
    have dbl : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ _ _
    refine ⟨n, ?_, ?_⟩
    · rw [wordOnes, hn, Nat.mod_eq_of_lt (by omega)]
    · intro j hj
      have hj' : j < r := by simpa using hj
      rw [List.take_replicate, min_eq_left (by omega), wordOnes, Nat.mod_eq_of_lt (by omega)]
      simp only [label, Nat.succ_ne_zero, if_false]
      omega

theorem oneLetter (S : Tables) :
    let x := fun (_ : Unit) (n : ℕ) => 1 % 2 ^ n
    Coherent (x ()) ∧ ∀ r : ℕ, FirstHit S x () (List.replicate r ()) ↔
      ∃ n : ℕ, r + 1 = 2 ^ n := by
  refine ⟨⟨fun n => Nat.mod_lt _ (by positivity), ?_⟩, firstHitOnes S⟩
  intro m n hmn
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hmn)

end OMA.S_mo_326224

open OMA.S_mo_326224

theorem OMA.solution : type_of% @OMA.S_mo_326224.main := by
  exact ⟨fun S _ x hx i => threeWords S x i (hx i), noExample, emptyCriticalFiber, oneLetter⟩
