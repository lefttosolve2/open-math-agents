import OMAStatements.S_mo_510071
import Mathlib

/-!
Part 1 and 2: a general averaging lemma `GEN`. Evaluating the cocycle identity at
`snoc g h` and summing over the `m` elements `h = s k` gives `δ B = (-1)^(p+1) m c`
with `B g = ∑ c (snoc g (s k))`, provided the sum is invariant under left translation
(true when `s` enumerates a finite group, or enumerates preimages of a finite quotient
through which `c` factors).
Part 3: induction on the page.
Part 4: `φ g` is killed by the order of `π g`, and `M` is torsion free.
-/

open OMA.S_mo_510071 in
theorem OMA.solution : type_of% @OMA.S_mo_510071.main := by
  let SN : ∀ {G : Type}, (n : ℕ) → (Fin n → G) → G → Fin (n + 1) → G :=
    fun n g h j => if hj : j.1 < n then g ⟨j.1, hj⟩ else h
  let MERGE : ∀ {G : Type} [Group G] (n : ℕ), Fin n → (Fin (n + 1) → G) → (Fin n → G) :=
    fun n i g j =>
      if _hlt : j.1 < i.1 then g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩
      else if _heq : j.1 = i.1 then
        g ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self n)⟩ * g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
      else g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
  have GEN : ∀ (K M G : Type) [CommRing K] [AddCommGroup M] [Module K M] [Group G]
      (m : ℕ) (m_inv : K), (m : K) * m_inv = 1 →
      ∀ (act : G → M →ₗ[K] M) (s : Fin m → G) (p : ℕ) (c : (Fin (p + 1) → G) → M),
      (∀ g : Fin (p + 1 + 1) → G,
        act (g ⟨0, Nat.succ_pos (p + 1)⟩) (c (fun j => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) +
        (∑ i : Fin (p + 1), ((-1 : K) ^ (i.1 + 1)) • c (MERGE (p + 1) i g)) +
        ((-1 : K) ^ (p + 1 + 1)) • c (fun j => g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self (p + 1))⟩)
          = 0) →
      (∀ (I : Fin p → G) (a : G), ∑ k : Fin m, c (SN p I (a * s k)) = ∑ k : Fin m, c (SN p I (s k))) →
      ∀ g : Fin (p + 1) → G,
        act (g ⟨0, Nat.succ_pos p⟩) (((-1 : K) ^ (p + 1) * m_inv) •
          ∑ k : Fin m, c (SN p (fun j => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) (s k))) +
        (∑ i : Fin p, ((-1 : K) ^ (i.1 + 1)) •
          (((-1 : K) ^ (p + 1) * m_inv) • ∑ k : Fin m, c (SN p (MERGE p i g) (s k)))) +
        ((-1 : K) ^ (p + 1)) • (((-1 : K) ^ (p + 1) * m_inv) •
          ∑ k : Fin m, c (SN p (fun j => g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self p)⟩) (s k)))
          = c g := by
    intro K M G _ _ _ _ m m_inv hm act s p c hc hre g
    have e0 : ∀ h : G, SN (p + 1) g h ⟨0, Nat.succ_pos (p + 1)⟩ = g ⟨0, Nat.succ_pos p⟩ :=
      fun h => dif_pos (Nat.succ_pos p)
    have eT : ∀ h : G, (fun j : Fin (p + 1) => SN (p + 1) g h ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) =
        SN p (fun j : Fin p => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) h := by
      intro h
      funext j
      simp only [SN]
      split_ifs <;> first | rfl | omega
    have eI : ∀ h : G,
        (fun j : Fin (p + 1) => SN (p + 1) g h ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self (p + 1))⟩) = g := by
      intro h
      funext j
      exact dif_pos j.2
    have eM : ∀ (h : G) (i : Fin p),
        MERGE (p + 1) (Fin.castSucc i) (SN (p + 1) g h) = SN p (MERGE p i g) h := by
      intro h i
      funext j
      simp only [MERGE, SN, Fin.val_castSucc]
      split_ifs <;> first | rfl | omega
    have eL : ∀ h : G, MERGE (p + 1) (Fin.last p) (SN (p + 1) g h) =
        SN p (fun j : Fin p => g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self p)⟩)
          (g ⟨p, Nat.lt_succ_self p⟩ * h) := by
      intro h
      funext j
      simp only [MERGE, SN, Fin.val_last]
      split_ifs <;> first | rfl | omega
    have hcoc : ∀ h : G,
        act (g ⟨0, Nat.succ_pos p⟩) (c (SN p (fun j : Fin p => g ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) h)) +
        (∑ i : Fin p, ((-1 : K) ^ (i.1 + 1)) • c (SN p (MERGE p i g) h) +
          ((-1 : K) ^ (p + 1)) • c (SN p (fun j : Fin p => g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self p)⟩)
            (g ⟨p, Nat.lt_succ_self p⟩ * h))) +
        ((-1 : K) ^ (p + 1 + 1)) • c g = 0 := by
      intro h
      have H0 := hc (SN (p + 1) g h)
      rw [Fin.sum_univ_castSucc] at H0
      simp only [Fin.val_castSucc, Fin.val_last, eM, eL, eT, eI, e0] at H0
      exact H0
    have hX := Finset.sum_eq_zero (s := Finset.univ) (fun k _ => hcoc (s k))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← map_sum (act (g ⟨0, Nat.succ_pos p⟩)), Finset.sum_comm] at hX
    simp only [← Finset.smul_sum] at hX
    rw [hre (fun j => g ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self p)⟩) (g ⟨p, Nat.lt_succ_self p⟩),
      Finset.sum_const, Finset.card_fin, ← add_assoc] at hX
    have hX' := eq_neg_of_add_eq_zero_left hX
    have hsq : ((-1 : K) ^ p) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hs : (-1 : K) ^ (p + 1) * m_inv * (-1 : K) ^ (p + 1 + 1) * m = -1 := by
      linear_combination (-((-1 : K) ^ p) ^ 2) * hm - hsq
    have hsc : ∀ (a : K) (x : M), a • ((-1 : K) ^ (p + 1) * m_inv) • x =
        ((-1 : K) ^ (p + 1) * m_inv) • a • x := fun a x => smul_comm _ _ _
    rw [map_smul]
    simp only [hsc]
    rw [← Finset.smul_sum, ← smul_add, ← smul_add, hX', smul_neg, ← Nat.cast_smul_eq_nsmul K,
      smul_smul, smul_smul, hs, neg_one_smul, neg_neg]
  refine (fun h1 => ⟨h1, ?_, ?_, ?_⟩) ?_
  · -- Part 1
    intro H K M _ _ _ _ m e m_inv hm act _ _ p merge coboundary c hc
    have : Fintype H := Fintype.ofEquiv _ e
    have hre : ∀ (a : H) (f : H → M), ∑ k : Fin m, f (a * e k) = ∑ k : Fin m, f (e k) := by
      intro a f
      rw [Equiv.sum_comp e f]
      exact Equiv.sum_comp (e.trans (Equiv.mulLeft a)) f
    exact ⟨fun x => ((-1 : K) ^ (p + 1) * m_inv) • ∑ k : Fin m, c (SN p x (e k)),
      fun g => GEN K M H m m_inv hm act (fun k => e k) p c hc
        (fun I a => hre a (fun y => c (SN p I y))) g⟩
  · -- Part 2
    intro G H K M _ _ _ _ _ m e m_inv hm π hπ actH _ _ p mergeG coboundaryG c cH hcH hsurj hcoc
    have : Fintype H := Fintype.ofEquiv _ e
    have hre : ∀ (a : H) (f : H → M), ∑ k : Fin m, f (a * e k) = ∑ k : Fin m, f (e k) := by
      intro a f
      rw [Equiv.sum_comp e f]
      exact Equiv.sum_comp (e.trans (Equiv.mulLeft a)) f
    have hs : ∀ k, π (Classical.choose (hsurj (e k))) = e k :=
      fun k => Classical.choose_spec (hsurj (e k))
    have hπsn : ∀ (n : ℕ) (x : Fin n → G) (y : G),
        (fun j => π (SN n x y j)) = SN n (fun j => π (x j)) (π y) := by
      intro n x y
      funext j
      simp only [SN]
      split_ifs <;> rfl
    refine ⟨fun x => ((-1 : K) ^ (p + 1) * m_inv) •
        ∑ k : Fin m, c (SN p x (Classical.choose (hsurj (e k)))),
      fun y => ((-1 : K) ^ (p + 1) * m_inv) • ∑ k : Fin m, cH (SN p y (e k)), ?_,
      fun g => GEN K M G m m_inv hm (fun x => actH (π x))
        (fun k => Classical.choose (hsurj (e k))) p c hcoc ?_ g⟩
    · intro x
      simp only [hcH, hπsn, hs]
    · intro I a
      simp only [hcH, hπsn, hπ, hs]
      exact hre (π a) (fun y => cH (SN p (fun j => π (I j)) y))
  · -- Part 3
    intro E _ d step hzero hiso hE2
    have van : ∀ r p q, 2 ≤ r → 1 ≤ p → ∀ x : E r p q, x = 0 := by
      intro r p q hr hp
      induction r, hr using Nat.le_induction with
      | base => exact hE2 p q hp
      | succ n hn ih => exact hzero n p q hn ih
    have dz : ∀ r p q, 2 ≤ r → ∀ x : E r p q, d r p q x = 0 :=
      fun r p q hr x => van r (p + r) _ hr (by omega) _
    refine ⟨van, dz, ?_⟩
    intro r q hr
    induction r, hr using Nat.le_induction with
    | base => exact ⟨AddMonoidHom.id _, fun x hx => hx, fun y => ⟨y, rfl⟩⟩
    | succ n hn ih =>
      obtain ⟨f, hf1, hf2⟩ := ih
      obtain ⟨hs1, hs2⟩ := hiso n q hn (fun x => dz n 0 q hn x)
      refine ⟨(step n q hn (fun x => dz n 0 q hn x)).comp f, fun x hx => hf1 x (hs1 _ hx), ?_⟩
      intro y
      obtain ⟨x, rfl⟩ := hs2 y
      obtain ⟨z, rfl⟩ := hf2 x
      exact ⟨z, rfl⟩
  · -- Part 4
    intro G H M _ _ _ m hm e π φ φH hπ hφ hhom hsurj htf g
    have : Finite H := Finite.of_equiv _ e
    have hφ1 : φ 1 = 0 := by
      have h := hhom 1 1
      rw [one_mul] at h
      simpa using h
    have hπ1 : π 1 = 1 := by
      have h := hπ 1 1
      rw [one_mul] at h
      simpa using h
    have hpφ : ∀ k : ℕ, φ (g ^ k) = k • φ g := by
      intro k
      induction k with
      | zero => rw [pow_zero, hφ1, zero_smul]
      | succ k ih => rw [pow_succ, hhom, ih, succ_nsmul]
    have hpπ : ∀ k : ℕ, π (g ^ k) = π g ^ k := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, hπ1]
      | succ k ih => rw [pow_succ, hπ, ih, pow_succ]
    have h := hpφ (orderOf (π g))
    rw [hφ (g ^ _), hpπ, pow_orderOf_eq_one, ← hπ1, ← hφ 1, hφ1] at h
    exact htf _ _ (orderOf_pos (π g)) h.symm
