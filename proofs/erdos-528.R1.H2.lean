import OMAReductions.R_erdos_528_R1

open OMA.S_erdos_528

namespace E528

def W (n k : ℕ) : Set (Fin (n + 1) → (Fin k → ℤ)) := {w | IsSelfAvoidingWalk n k w}

def stp (k : ℕ) (p : Fin k × Bool) : Fin k → ℤ := Pi.single p.1 (if p.2 then 1 else -1)

lemma unit_step (k : ℕ) (d : Fin k → ℤ) (h : ∑ j, |d j| = 1) : ∃ p : Fin k × Bool, d = stp k p := by
  have hex : ∃ j, d j ≠ 0 := by
    by_contra hc
    have : ∑ j, |d j| = 0 := Finset.sum_eq_zero (fun j _ => by
      have : d j = 0 := by
        by_contra h0
        exact hc ⟨j, h0⟩
      simp [this])
    omega
  obtain ⟨j, hj⟩ := hex
  have hsplit := Finset.add_sum_erase Finset.univ (fun j => |d j|) (Finset.mem_univ j)
  have h1 : 1 ≤ |d j| := Int.one_le_abs hj
  have h2 : 0 ≤ ∑ i ∈ Finset.univ.erase j, |d i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hj1 : |d j| = 1 := by omega
  have h3 : ∑ i ∈ Finset.univ.erase j, |d i| = 0 := by omega
  have h4 : ∀ i, i ≠ j → d i = 0 := by
    intro i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp h3 i
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    exact abs_eq_zero.mp this
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hj1 with hv | hv
  · refine ⟨(j, true), funext fun i => ?_⟩
    unfold stp
    by_cases hi : i = j
    · subst hi
      simp [hv]
    · simp [hi, h4 i hi]
  · refine ⟨(j, false), funext fun i => ?_⟩
    unfold stp
    by_cases hi : i = j
    · subst hi
      simp [hv]
    · simp [hi, h4 i hi]

def nbrs (k : ℕ) (v : Fin k → ℤ) : Finset (Fin k → ℤ) :=
  Finset.univ.image (fun p => v + stp k p)

lemma card_nbrs (k : ℕ) (v : Fin k → ℤ) : (nbrs k v).card ≤ 2 * k := by
  refine Finset.card_image_le.trans ?_
  simp [mul_comm]

lemma mem_nbrs (k : ℕ) (u v : Fin k → ℤ) (h : ∑ j, |u j - v j| = 1) : u ∈ nbrs k v := by
  obtain ⟨p, hp⟩ := unit_step k (fun j => u j - v j) h
  refine Finset.mem_image.mpr ⟨p, Finset.mem_univ _, ?_⟩
  rw [← hp]
  funext j
  simp

lemma restrict_mem (n k : ℕ) (w : Fin (n + 2) → (Fin k → ℤ)) (h : w ∈ W (n + 1) k) :
    (fun i : Fin (n + 1) => w i.castSucc) ∈ W n k := by
  obtain ⟨h0, hs, hi⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simpa using h0
  · intro i
    have := hs i.castSucc
    rwa [Fin.succ_castSucc] at this
  · exact hi.comp (Fin.castSucc_injective _)

lemma ext_last (n k : ℕ) (w w' : Fin (n + 2) → (Fin k → ℤ))
    (h : (fun i : Fin (n + 1) => w i.castSucc) = fun i : Fin (n + 1) => w' i.castSucc)
    (hl : w (Fin.last (n + 1)) = w' (Fin.last (n + 1))) : w = w' := by
  funext i
  induction i using Fin.lastCases with
  | last => exact hl
  | cast i => exact congrFun h i

lemma finite_W (k : ℕ) : ∀ n, (W n k).Finite := by
  intro n
  induction n with
  | zero =>
    refine Set.Finite.subset (Set.finite_singleton (fun _ => 0)) ?_
    intro w hw
    rw [Set.mem_singleton_iff]
    funext i
    have : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    rw [this]
    exact hw.1
  | succ n ih =>
    have : W (n + 1) k ⊆ ⋃ v ∈ W n k, (fun u => Fin.snoc (α := fun _ => Fin k → ℤ) v u) ''
        (nbrs k (v (Fin.last n)) : Set (Fin k → ℤ)) := by
      intro w hw
      refine Set.mem_biUnion (restrict_mem n k w hw) ?_
      refine ⟨w (Fin.last (n + 1)), ?_, ?_⟩
      · have := hw.2.1 (Fin.last n)
        rw [Fin.succ_last] at this
        exact mem_nbrs k _ _ this
      · exact Fin.snoc_init_self w
    exact Set.Finite.subset (ih.biUnion fun v _ => (Finset.finite_toSet _).image _) this

lemma upper (k : ℕ) (hk : 1 ≤ k) : ∀ n, (finite_W k (n + 1)).toFinset.card ≤ 2 * k * (2 * k - 1) ^ n := by
  classical
  intro n
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    refine le_trans (Finset.card_le_card_of_injOn (fun w => w (Fin.last 1)) (t := nbrs k 0)
      ?_ ?_) (card_nbrs k 0)
    · intro w hw
      have hw' : w ∈ W 1 k := (finite_W k 1).mem_toFinset.mp hw
      have := hw'.2.1 0
      have e : (0 : Fin 1).succ = Fin.last 1 := rfl
      have e2 : (0 : Fin 1).castSucc = 0 := rfl
      rw [e, e2, hw'.1] at this
      exact mem_nbrs k _ _ this
    · intro w hw w' hw' he
      have a : w ∈ W 1 k := (finite_W k 1).mem_toFinset.mp hw
      have b : w' ∈ W 1 k := (finite_W k 1).mem_toFinset.mp hw'
      refine ext_last 0 k w w' (funext fun i => ?_) he
      have : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      subst this
      exact a.1.trans b.1.symm
  | succ n ih =>
    set S := (finite_W k (n + 1 + 1)).toFinset with hS
    set T := (finite_W k (n + 1)).toFinset with hT
    set r : (Fin (n + 3) → (Fin k → ℤ)) → (Fin (n + 2) → (Fin k → ℤ)) :=
      fun w i => w i.castSucc with hr
    have hmaps : S.image r ⊆ T := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact (finite_W k (n + 1)).mem_toFinset.mpr
        (restrict_mem (n + 1) k w ((finite_W k _).mem_toFinset.mp hw))
    have hfib : ∀ v ∈ S.image r, (S.filter fun w => r w = v).card ≤ 2 * k - 1 := by
      intro v hv
      have hvT : v ∈ W (n + 1) k := (finite_W k (n + 1)).mem_toFinset.mp (hmaps hv)
      set a := v (Fin.last (n + 1)) with ha
      set b := v (Fin.last n).castSucc with hb
      have hba : b ∈ nbrs k a := by
        have := hvT.2.1 (Fin.last n)
        rw [Fin.succ_last] at this
        refine mem_nbrs k _ _ ?_
        rw [← this]
        exact Finset.sum_congr rfl (fun j _ => abs_sub_comm _ _)
      have hc : ((nbrs k a).erase b).card ≤ 2 * k - 1 := by
        rw [Finset.card_erase_of_mem hba]
        have := card_nbrs k a
        omega
      refine le_trans (Finset.card_le_card_of_injOn (fun w => w (Fin.last (n + 2))) ?_ ?_) hc
      · intro w hw
        obtain ⟨hwS, hrw⟩ := Finset.mem_filter.mp hw
        have hwW : w ∈ W (n + 2) k := (finite_W k _).mem_toFinset.mp hwS
        have ea : w (Fin.last (n + 1)).castSucc = a := congrFun hrw (Fin.last (n + 1))
        have eb : w (Fin.last n).castSucc.castSucc = b := congrFun hrw (Fin.last n).castSucc
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro h
          rw [← eb] at h
          have := congrArg Fin.val (hwW.2.2 h)
          simp at this
        · have := hwW.2.1 (Fin.last (n + 1))
          rw [Fin.succ_last, ea] at this
          exact mem_nbrs k _ _ this
      · intro w hw w' hw' he
        have h1 := (Finset.mem_filter.mp hw).2
        have h2 := (Finset.mem_filter.mp hw').2
        exact ext_last (n + 1) k w w' (h1.trans h2.symm) he
    have h := Finset.card_le_mul_card_image S (2 * k - 1) hfib
    refine h.trans ?_
    have := Nat.mul_le_mul_left (2 * k - 1) ((Finset.card_le_card hmaps).trans ih)
    refine this.trans (le_of_eq ?_)
    rw [pow_succ]
    ring

def path (n k : ℕ) (g : Fin n → Fin k) : Fin (n + 1) → (Fin k → ℤ) :=
  fun i j => ((Finset.univ.filter fun t : Fin n => t.val < i.val ∧ g t = j).card : ℤ)

lemma path_step (n k : ℕ) (g : Fin n → Fin k) (i : Fin n) (j : Fin k) :
    path n k g i.succ j = path n k g i.castSucc j + if g i = j then 1 else 0 := by
  unfold path
  have e : (Finset.univ.filter fun t : Fin n => t.val < i.succ.val ∧ g t = j) =
      (Finset.univ.filter fun t : Fin n => t.val < i.castSucc.val ∧ g t = j) ∪
        (if g i = j then {i} else ∅) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.val_succ,
      Fin.val_castSucc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : t = i
      · subst h
        right
        simp [h2]
      · left
        have : t.val ≠ i.val := fun e => h (Fin.ext e)
        exact ⟨by omega, h2⟩
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨by omega, h2⟩
      · split_ifs at h with hg
        · rw [Finset.mem_singleton] at h
          subst h
          exact ⟨by omega, hg⟩
        · simp at h
  rw [e, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro t ht h
    split_ifs at h with hg
    · rw [Finset.mem_singleton] at h
      subst h
      simp at ht
    · simp at h

lemma path_sum (n k : ℕ) (g : Fin n → Fin k) :
    ∀ m (h : m < n + 1), ∑ j, path n k g ⟨m, h⟩ j = m := by
  intro m
  induction m with
  | zero =>
    intro h
    refine Finset.sum_eq_zero (fun j _ => ?_)
    unfold path
    simp
  | succ m ih =>
    intro h
    have hm : m < n := by omega
    have e : (⟨m + 1, h⟩ : Fin (n + 1)) = (⟨m, hm⟩ : Fin n).succ := rfl
    have e2 : (⟨m, hm⟩ : Fin n).castSucc = ⟨m, by omega⟩ := rfl
    rw [e]
    simp only [path_step]
    rw [Finset.sum_add_distrib, e2, ih]
    simp

lemma path_mem (n k : ℕ) (g : Fin n → Fin k) : path n k g ∈ W n k := by
  refine ⟨?_, ?_, ?_⟩
  · funext j
    unfold path
    simp
  · intro i
    have : ∀ j, |path n k g i.succ j - path n k g i.castSucc j| = if g i = j then (1 : ℤ) else 0 := by
      intro j
      rw [path_step]
      split_ifs <;> simp
    simp only [this]
    simp
  · intro a b h
    have h1 := path_sum n k g a.val a.isLt
    have h2 := path_sum n k g b.val b.isLt
    rw [Fin.eta] at h1 h2
    rw [h] at h1
    apply Fin.ext
    omega

lemma path_inj (n k : ℕ) : Function.Injective (path n k) := by
  intro g g' h
  funext i
  have h1 := path_step n k g i (g i)
  have h2 := path_step n k g' i (g i)
  rw [← h, h1, if_pos rfl] at h2
  by_contra hc
  rw [if_neg (fun e => hc e.symm)] at h2
  omega

lemma lower (n k : ℕ) : k ^ n ≤ (finite_W k n).toFinset.card := by
  classical
  have h := Finset.card_le_card_of_injOn (path n k) (s := Finset.univ) (t := (finite_W k n).toFinset)
    (fun g _ => (finite_W k n).mem_toFinset.mpr (path_mem n k g)) (path_inj n k).injOn
  simpa using h

end E528

theorem OMA.solution : OMA.R_erdos_528_R1.H2 := by
  intro k n hk
  have e : ∀ m, f m k = (E528.finite_W k m).toFinset.card := fun m =>
    Set.ncard_eq_toFinset_card _ (E528.finite_W k m)
  constructor
  · rw [e]
    exact_mod_cast E528.lower n k
  · rw [e]
    have h := E528.upper k hk n
    have h2 : (((2 * k * (2 * k - 1) ^ n : ℕ)) : ℝ) = 2 * k * (2 * (k : ℝ) - 1) ^ n := by
      push_cast [Nat.cast_sub (show 1 ≤ 2 * k by omega)]
      ring
    rw [← h2]
    exact_mod_cast h
