import OMAStatements.S_mo_324534
import Mathlib

open OMA.S_mo_324534

theorem OMA.Q324534 (g : ℕ) (hg : 0 < g) (m c : ℕ) (hc : c < g) :
    ∑ r ∈ Finset.range g, (if (m + r) % g = c then (1 : ℤ) else 0) = 1 := by
  haveI : NeZero g := ⟨hg.ne'⟩
  have key : ∀ r, r < g →
      ((m + r) % g = c ↔ r = ((c : ZMod g) - (m : ZMod g)).val) := by
    intro r hr
    have h1 : (m + r) % g = c ↔ (m + r) % g = c % g := by rw [Nat.mod_eq_of_lt hc]
    rw [h1, ← ZMod.natCast_eq_natCast_iff']
    push_cast
    constructor
    · intro h
      have h2 : (r : ZMod g) = (c : ZMod g) - (m : ZMod g) := by
        rw [← h]
        ring
      rw [← h2, ZMod.val_natCast_of_lt hr]
    · intro h
      have h2 : (r : ZMod g) = (c : ZMod g) - (m : ZMod g) := by
        rw [h, ZMod.natCast_zmod_val]
      rw [h2]
      ring
  rw [Finset.sum_eq_single ((c : ZMod g) - (m : ZMod g)).val]
  · rw [if_pos ((key _ (ZMod.val_lt _)).2 rfl)]
  · intro r hr hne
    rw [if_neg (fun h => hne ((key r (Finset.mem_range.1 hr)).1 h))]
  · intro h
    exact absurd (Finset.mem_range.2 (ZMod.val_lt _)) h

theorem OMA.P324534 (g : ℕ) (hg : 2 ≤ g) (m : ℕ) :
    ∑ r ∈ Finset.range g, ((if (m + r) % g = 0 then (1 : ℤ) else 0)
      - (if (m + r) % g = 1 then (1 : ℤ) else 0)) = 0 := by
  rw [Finset.sum_sub_distrib, OMA.Q324534 g (by omega) m 0 (by omega),
    OMA.Q324534 g (by omega) m 1 (by omega), sub_self]

theorem OMA.R324534 (g : ℕ) (hg : 2 ≤ g) (i : ℕ) : ∀ k : ℕ,
    ∑ t ∈ Finset.range (g * k), ((if (i + t) % g = 0 then (1 : ℤ) else 0)
      - (if (i + t) % g = 1 then (1 : ℤ) else 0)) = 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
    have h := OMA.P324534 g hg (i + g * k)
    refine (Finset.sum_congr rfl fun x _ => ?_).trans h
    rw [add_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_324534.main := by
  intro n w hw hwn hgcd
  have hn : 0 < n := by omega
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd n w := ⟨_, rfl⟩
  have hg2 : 2 ≤ g := by omega
  have hgn : g ∣ n := hgdef ▸ Nat.gcd_dvd_left n w
  obtain ⟨k, hk⟩ : g ∣ w := hgdef ▸ Nat.gcd_dvd_right n w
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j => (if (j : ℕ) % g = 0 then (1 : ℤ) else 0)
    - (if (j : ℕ) % g = 1 then (1 : ℤ) else 0), ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 ⟨0, hn⟩
    have hz : (0 : ℕ) % g = 0 := Nat.zero_mod g
    have hz1 : ¬ ((0 : ℕ) % g = 1) := by omega
    have h2 : (if (0 : ℕ) % g = 0 then (1 : ℤ) else 0) - (if (0 : ℕ) % g = 1 then (1 : ℤ) else 0)
        = 0 := h1
    rw [if_pos hz, if_neg hz1] at h2
    norm_num at h2
  · funext i
    have hA : ∀ j : Fin n, cyclicBand n w i j
        = ∑ t ∈ Finset.range w, (if (i.val + t) % n = j.val then (1 : ℤ) else 0) := by
      intro j
      show (if ∃ t < w, (i.val + t) % n = j.val then (1 : ℤ) else 0) = _
      by_cases h : ∃ t < w, (i.val + t) % n = j.val
      · obtain ⟨t0, ht0, e0⟩ := h
        rw [if_pos ⟨t0, ht0, e0⟩, Finset.sum_eq_single t0]
        · rw [if_pos e0]
        · intro t ht hne
          rw [if_neg]
          intro e
          apply hne
          have htw := Finset.mem_range.1 ht
          have hmod : (i.val + t) % n = (i.val + t0) % n := e.trans e0.symm
          have h2 : t % n = t0 % n := Nat.ModEq.add_left_cancel' i.val hmod
          rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
        · intro hnot
          exact absurd (Finset.mem_range.2 ht0) hnot
      · rw [if_neg h]
        symm
        refine Finset.sum_eq_zero fun t ht => ?_
        rw [if_neg]
        intro e
        exact h ⟨t, Finset.mem_range.1 ht, e⟩
    have hsum : ∑ j : Fin n, cyclicBand n w i j * ((if (j : ℕ) % g = 0 then (1 : ℤ) else 0)
          - (if (j : ℕ) % g = 1 then (1 : ℤ) else 0))
        = ∑ t ∈ Finset.range w, ((if (i.val + t) % g = 0 then (1 : ℤ) else 0)
          - (if (i.val + t) % g = 1 then (1 : ℤ) else 0)) := by
      simp only [hA, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single (⟨(i.val + t) % n, Nat.mod_lt _ hn⟩ : Fin n)]
      · rw [if_pos rfl, one_mul]
        show (if ((i.val + t) % n) % g = 0 then (1 : ℤ) else 0)
          - (if ((i.val + t) % n) % g = 1 then (1 : ℤ) else 0) = _
        rw [Nat.mod_mod_of_dvd _ hgn]
      · intro j _ hne
        rw [if_neg, zero_mul]
        intro e
        apply hne
        exact Fin.ext e.symm
      · intro h
        exact absurd (Finset.mem_univ _) h
    show ∑ j, cyclicBand n w i j * ((if (j : ℕ) % g = 0 then (1 : ℤ) else 0)
      - (if (j : ℕ) % g = 1 then (1 : ℤ) else 0)) = 0
    rw [hsum, hk]
    exact OMA.R324534 g hg2 i.val k
