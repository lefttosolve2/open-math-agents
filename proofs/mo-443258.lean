import OMAStatements.S_mo_443258

-- Problem: Catalan numbers from matchings?
-- Upstream: formal-conjectures statements/mo-443258.lean:0 (declaration OMA.S_mo_443258.main)
-- Credit: @oddscope11 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Idea. Take the path 1..n (n = 2k+1, m = n+1) and a hub 0 joined to J pendant leaves and to the path
-- vertices in U. Deleting the hub shows that this graph has (1+J) F_m + sum_{j in U} F_j F_{m-j} matchings.
-- The subset sums of F_j F_{m-j} hit every residue mod F_m, so U and J can be chosen to give any N with m F_m <= N.
-- Taking k maximal keeps the number of vertices O(log N), hence linear in n for N = catalan n.
-- Scope: this proves the stated target (linearly many vertices). It does not provide a family in which the Catalan
-- recursion is visible, which the edit to the MathOverflow question also asks for informally.

open Finset
namespace OMA443

/-- every t ≤ 2 F_k F_{k+1} is a sum of two subset sums of the squares F_1^2..F_k^2 -/
lemma two_subsets (k : ℕ) : ∀ t : ℕ, t ≤ 2 * Nat.fib k * Nat.fib (k + 1) →
    ∃ A B : Finset ℕ, A ⊆ Icc 1 k ∧ B ⊆ Icc 1 k ∧
      (∑ j ∈ A, Nat.fib j ^ 2) + (∑ j ∈ B, Nat.fib j ^ 2) = t := by
  induction k with
  | zero =>
    intro t ht
    refine ⟨∅, ∅, by simp, by simp, ?_⟩
    simp at ht ⊢
    exact ht.symm
  | succ k ih =>
    intro t ht
    have hrec : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have hpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (Nat.succ_pos k)
    have hkey : Nat.fib (k + 1) ^ 2 ≤ 2 * Nat.fib k * Nat.fib (k + 1) + 1 := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp
      · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        have h1 : Nat.fib (i + 2) = Nat.fib i + Nat.fib (i + 1) := Nat.fib_add_two
        have h2 : Nat.fib i ≤ Nat.fib (i + 1) := Nat.fib_le_fib_succ
        have : Nat.fib (i + 1 + 1) ≤ 2 * Nat.fib (i + 1) := by
          show Nat.fib (i + 2) ≤ _
          omega
        nlinarith [this]
    have hbound : t ≤ 2 * Nat.fib k * Nat.fib (k + 1) + 2 * Nat.fib (k + 1) ^ 2 := by
      have : 2 * Nat.fib (k + 1) * Nat.fib (k + 1 + 1) =
          2 * Nat.fib k * Nat.fib (k + 1) + 2 * Nat.fib (k + 1) ^ 2 := by
        show 2 * Nat.fib (k + 1) * Nat.fib (k + 2) = _
        rw [hrec]; ring
      omega
    have hnot : ∀ C : Finset ℕ, C ⊆ Icc 1 k → k + 1 ∉ C := by
      intro C hC h
      have := Finset.mem_Icc.mp (hC h); omega
    have hsub : ∀ C : Finset ℕ, C ⊆ Icc 1 k → C ⊆ Icc 1 (k + 1) := by
      intro C hC x hx
      have := Finset.mem_Icc.mp (hC hx)
      exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    have hsub' : ∀ C : Finset ℕ, C ⊆ Icc 1 k → insert (k + 1) C ⊆ Icc 1 (k + 1) := by
      intro C hC x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩
      · exact hsub C hC hx
    by_cases h2 : 2 * Nat.fib (k + 1) ^ 2 ≤ t
    · obtain ⟨A, B, hA, hB, hs⟩ := ih (t - 2 * Nat.fib (k + 1) ^ 2) (by omega)
      refine ⟨insert (k + 1) A, insert (k + 1) B, hsub' A hA, hsub' B hB, ?_⟩
      rw [sum_insert (hnot A hA), sum_insert (hnot B hB)]
      omega
    · by_cases h1 : Nat.fib (k + 1) ^ 2 ≤ t
      · obtain ⟨A, B, hA, hB, hs⟩ := ih (t - Nat.fib (k + 1) ^ 2) (by omega)
        refine ⟨insert (k + 1) A, B, hsub' A hA, hsub B hB, ?_⟩
        rw [sum_insert (hnot A hA)]
        omega
      · obtain ⟨A, B, hA, hB, hs⟩ := ih t (by omega)
        exact ⟨A, B, hsub A hA, hsub B hB, hs⟩

lemma two_subsets' (k t : ℕ) (ht : t < Nat.fib (2 * k + 2)) :
    ∃ A B : Finset ℕ, A ⊆ Icc 1 k ∧ B ⊆ Icc 1 (k + 1) ∧
      (∑ j ∈ A, Nat.fib j ^ 2) + (∑ j ∈ B, Nat.fib j ^ 2) = t := by
  have hfib : Nat.fib (2 * k + 2) = 2 * Nat.fib k * Nat.fib (k + 1) + Nat.fib (k + 1) ^ 2 := by
    have h := Nat.fib_two_mul_add_two k
    rw [h]
    ring
  have hsub : ∀ C : Finset ℕ, C ⊆ Icc 1 k → C ⊆ Icc 1 (k + 1) := by
    intro C hC x hx
    have := Finset.mem_Icc.mp (hC hx)
    exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
  by_cases h : t ≤ 2 * Nat.fib k * Nat.fib (k + 1)
  · obtain ⟨A, B, hA, hB, hs⟩ := two_subsets k t h
    exact ⟨A, B, hA, hsub B hB, hs⟩
  · have hkey : Nat.fib (k + 1) ^ 2 ≤ 2 * Nat.fib k * Nat.fib (k + 1) + 1 := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp
      · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        have h1 : Nat.fib (i + 2) = Nat.fib i + Nat.fib (i + 1) := Nat.fib_add_two
        have h2 : Nat.fib i ≤ Nat.fib (i + 1) := Nat.fib_le_fib_succ
        have : Nat.fib (i + 1 + 1) ≤ 2 * Nat.fib (i + 1) := by
          show Nat.fib (i + 2) ≤ _
          omega
        nlinarith [this]
    obtain ⟨A, B, hA, hB, hs⟩ := two_subsets k (t - Nat.fib (k + 1) ^ 2) (by omega)
    refine ⟨A, insert (k + 1) B, hA, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩
      · exact hsub B hB hx
    · have : k + 1 ∉ B := by
        intro h
        have := Finset.mem_Icc.mp (hB h); omega
      rw [sum_insert this]
      omega

lemma fib_sub_zmod (m : ℕ) (hm : 1 ≤ m) (j : ℕ) (hj : j ≤ m) :
    ((Nat.fib (m - j) : ℕ) : ZMod (Nat.fib m)) =
      (-1) ^ (j + 1) * (Nat.fib (m + 1) : ZMod (Nat.fib m)) * (Nat.fib j : ZMod (Nat.fib m)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih, hj with
    | 0, _, _ => simp
    | 1, _, hj =>
      obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      have h : Nat.fib (i + 1 + 1) = Nat.fib i + Nat.fib (i + 1) := Nat.fib_add_two
      simp [h]
    | j + 2, ih, hj =>
      have h1 := ih j (by omega) (by omega)
      have h2 := ih (j + 1) (by omega) (by omega)
      have h : Nat.fib (m - j) = Nat.fib (m - (j + 2)) + Nat.fib (m - (j + 1)) := by
        obtain ⟨i, rfl⟩ : ∃ i, m = i + (j + 2) := ⟨m - (j + 2), by omega⟩
        have e1 : i + (j + 2) - j = i + 2 := by omega
        have e2 : i + (j + 2) - (j + 2) = i := by omega
        have e3 : i + (j + 2) - (j + 1) = i + 1 := by omega
        rw [e1, e2, e3]; exact Nat.fib_add_two
      have hc : ((Nat.fib (m - j) : ℕ) : ZMod (Nat.fib m)) =
          (Nat.fib (m - (j + 2)) : ℕ) + (Nat.fib (m - (j + 1)) : ℕ) := by
        rw [h]; push_cast; rfl
      have hf : (Nat.fib (j + 2) : ZMod (Nat.fib m)) =
          (Nat.fib j : ZMod (Nat.fib m)) + (Nat.fib (j + 1) : ZMod (Nat.fib m)) := by
        rw [Nat.fib_add_two]; push_cast; rfl
      have : ((Nat.fib (m - (j + 2)) : ℕ) : ZMod (Nat.fib m)) =
          (Nat.fib (m - j) : ℕ) - (Nat.fib (m - (j + 1)) : ℕ) := by
        rw [hc]; ring
      rw [this, h1, h2, hf]
      ring

lemma sign_sum {R : Type*} [CommRing R] (A N : Finset ℕ) (x : ℕ → R)
    (hN : ∀ j ∈ N, Even j) (hA : ∀ j ∈ A, Even j → j ∈ N) :
    ∑ j ∈ symmDiff A N, (-1 : R) ^ (j + 1) * x j = ∑ j ∈ A, x j - ∑ j ∈ N, x j := by
  have hd : Disjoint (A \ N) (N \ A) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_sdiff.mp ha).1
  have e : symmDiff A N = (A \ N) ∪ (N \ A) := by
    ext a; simp [Finset.mem_symmDiff]
  rw [e, sum_union hd]
  have h1 : ∑ j ∈ A \ N, (-1 : R) ^ (j + 1) * x j = ∑ j ∈ A \ N, x j := by
    refine sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_sdiff.mp hj
    have : ¬ Even j := fun h => hj'.2 (hA j hj'.1 h)
    have ho : Even (j + 1) := by
      rw [Nat.even_add_one]; exact this
    rw [ho.neg_one_pow, one_mul]
  have h2 : ∑ j ∈ N \ A, (-1 : R) ^ (j + 1) * x j = - ∑ j ∈ N \ A, x j := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_sdiff.mp hj
    have ho : Odd (j + 1) := (hN j hj'.1).add_one
    rw [ho.neg_one_pow]; ring
  have h3 : ∑ j ∈ A, x j = ∑ j ∈ A \ N, x j + ∑ j ∈ A ∩ N, x j := by
    rw [← sum_union (disjoint_sdiff_inter A N), sdiff_union_inter]
  have h4 : ∑ j ∈ N, x j = ∑ j ∈ N \ A, x j + ∑ j ∈ A ∩ N, x j := by
    rw [inter_comm A N, ← sum_union (disjoint_sdiff_inter N A), sdiff_union_inter]
  rw [h1, h2, h3, h4]; ring

/-- residues: subset sums of F_j F_{m-j} hit every residue mod F_m, m = 2k+2 -/
lemma residues (k m : ℕ) (hm : m = 2 * k + 2) (r : ZMod (Nat.fib m)) :
    ∃ U : Finset ℕ, U ⊆ Icc 1 (2 * k + 1) ∧
      ((∑ j ∈ U, Nat.fib j * Nat.fib (m - j) : ℕ) : ZMod (Nat.fib m)) = r := by
  have hpos : 0 < Nat.fib m := Nat.fib_pos.mpr (by omega)
  have : NeZero (Nat.fib m) := ⟨hpos.ne'⟩
  have hcop : Nat.Coprime (Nat.fib (m + 1)) (Nat.fib m) := (Nat.fib_coprime_fib_succ m).symm
  let u : (ZMod (Nat.fib m))ˣ := ZMod.unitOfCoprime (Nat.fib (m + 1)) hcop
  have hu : (u : ZMod (Nat.fib m)) = (Nat.fib (m + 1) : ZMod (Nat.fib m)) :=
    ZMod.coe_unitOfCoprime _ hcop
  let x : ℕ → ZMod (Nat.fib m) := fun j => (Nat.fib j : ZMod (Nat.fib m)) ^ 2
  let NA := (Icc 1 k).filter Even
  let NB := (Icc 1 (k + 1)).filter Even
  let c : ZMod (Nat.fib m) := (↑u⁻¹ : ZMod (Nat.fib m)) * r + (∑ j ∈ NA, x j + ∑ j ∈ NB, x j)
  obtain ⟨A, B, hA, hB, hs⟩ := two_subsets' k c.val (hm ▸ ZMod.val_lt c)
  have hd : ∀ j, j ≤ m → ((Nat.fib j * Nat.fib (m - j) : ℕ) : ZMod (Nat.fib m)) =
      u * ((-1) ^ (j + 1) * x j) := by
    intro j hj
    push_cast
    rw [fib_sub_zmod m (by omega) j hj, hu]
    ring
  have hsA : ∑ j ∈ symmDiff A NA, (-1 : ZMod (Nat.fib m)) ^ (j + 1) * x j
      = ∑ j ∈ A, x j - ∑ j ∈ NA, x j := by
    apply sign_sum
    · intro j hj; exact (mem_filter.mp hj).2
    · intro j hj he; exact mem_filter.mpr ⟨hA hj, he⟩
  have hsB : ∑ j ∈ symmDiff B NB, (-1 : ZMod (Nat.fib m)) ^ (j + 1) * x j
      = ∑ j ∈ B, x j - ∑ j ∈ NB, x j := by
    apply sign_sum
    · intro j hj; exact (mem_filter.mp hj).2
    · intro j hj he; exact mem_filter.mpr ⟨hB hj, he⟩
  have hAr : ∀ j ∈ symmDiff A NA, 1 ≤ j ∧ j ≤ k := by
    intro j hj
    rcases Finset.mem_symmDiff.mp hj with h | h
    · exact mem_Icc.mp (hA h.1)
    · exact mem_Icc.mp (mem_filter.mp h.1).1
  have hBr : ∀ j ∈ symmDiff B NB, 1 ≤ j ∧ j ≤ k + 1 := by
    intro j hj
    rcases Finset.mem_symmDiff.mp hj with h | h
    · exact mem_Icc.mp (hB h.1)
    · exact mem_Icc.mp (mem_filter.mp h.1).1
  have hinj : Set.InjOn (fun j => m - j) (symmDiff A NA : Finset ℕ) := by
    intro a ha b hb hab
    have h1 := hAr a (Finset.mem_coe.mp ha)
    have h2 := hAr b (Finset.mem_coe.mp hb)
    simp only at hab
    omega
  refine ⟨(symmDiff A NA).image (fun j => m - j) ∪ symmDiff B NB, ?_, ?_⟩
  · intro j hj
    rcases mem_union.mp hj with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have := hAr i hi
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · have := hBr j h
      exact mem_Icc.mpr ⟨by omega, by omega⟩
  · have hdisj : Disjoint ((symmDiff A NA).image (fun j => m - j)) (symmDiff B NB) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      have h1 := hAr i hi
      have h2 := hBr _ hb
      omega
    rw [sum_union hdisj, sum_image hinj, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    have e1 : ∑ j ∈ symmDiff A NA, ((Nat.fib (m - j) * Nat.fib (m - (m - j)) : ℕ) : ZMod (Nat.fib m))
        = u * (∑ j ∈ A, x j - ∑ j ∈ NA, x j) := by
      rw [← hsA, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have := hAr j hj
      have e : m - (m - j) = j := by omega
      rw [e, mul_comm (Nat.fib (m - j)), hd j (by omega)]
    have e2 : ∑ j ∈ symmDiff B NB, ((Nat.fib j * Nat.fib (m - j) : ℕ) : ZMod (Nat.fib m))
        = u * (∑ j ∈ B, x j - ∑ j ∈ NB, x j) := by
      rw [← hsB, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have := hBr j hj
      rw [hd j (by omega)]
    rw [e1, e2]
    have hcv : ((∑ j ∈ A, x j) + ∑ j ∈ B, x j : ZMod (Nat.fib m)) = c := by
      have := congrArg (fun t : ℕ => (t : ZMod (Nat.fib m))) hs
      simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_pow, ZMod.natCast_val, ZMod.cast_id', id] at this
      exact this
    have : (u : ZMod (Nat.fib m)) * (∑ j ∈ A, x j - ∑ j ∈ NA, x j) +
        u * (∑ j ∈ B, x j - ∑ j ∈ NB, x j) =
        u * (c - (∑ j ∈ NA, x j + ∑ j ∈ NB, x j)) := by
      rw [← hcv]; ring
    rw [this]
    simp only [c, add_sub_cancel_right]
    rw [← mul_assoc, Units.mul_inv, one_mul]

section count
variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- matchings supported in `S`, as involutions -/
noncomputable def Mset (G : SimpleGraph V) (S : Finset V) : Finset (Equiv.Perm V) :=
  univ.filter (fun f => (∀ v, f (f v) = v) ∧ ∀ v, f v ≠ v → v ∈ S ∧ G.Adj v (f v))

noncomputable def mc (G : SimpleGraph V) (S : Finset V) : ℕ := (Mset G S).card

lemma mem_Mset {G : SimpleGraph V} {S : Finset V} {f : Equiv.Perm V} :
    f ∈ Mset G S ↔ (∀ v, f (f v) = v) ∧ ∀ v, f v ≠ v → v ∈ S ∧ G.Adj v (f v) := by
  classical
  simp [Mset]

/-- drop vertices without neighbours in `S` -/
lemma mc_drop (G : SimpleGraph V) (S T : Finset V) (hTS : T ⊆ S)
    (h : ∀ a ∈ S, a ∉ T → ∀ b ∈ S, ¬ G.Adj a b) : mc G S = mc G T := by
  unfold mc
  congr 1
  ext f
  rw [mem_Mset, mem_Mset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v hv => ?_⟩
    obtain ⟨hvS, hadj⟩ := h2 v hv
    refine ⟨?_, hadj⟩
    by_contra hvT
    have hfv : f v ∈ S := by
      refine (h2 (f v) ?_).1
      rw [h1 v]
      exact fun e => hv e.symm
    exact h v hvS hvT (f v) hfv hadj
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun v hv => ⟨hTS (h2 v hv).1, (h2 v hv).2⟩⟩

lemma mc_empty (G : SimpleGraph V) : mc G ∅ = 1 := by
  unfold mc
  rw [Finset.card_eq_one]
  refine ⟨1, ?_⟩
  ext f
  rw [mem_Mset, mem_singleton]
  constructor
  · rintro ⟨_, h2⟩
    ext v
    by_contra hv
    have := (h2 v hv).1
    simp at this
  · rintro rfl
    exact ⟨fun v => rfl, fun v hv => absurd rfl hv⟩

lemma mc_rec (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) (hv : v ∈ S) :
    mc G S = mc G (S.erase v) +
      ∑ w ∈ S.filter (fun w => G.Adj v w), mc G ((S.erase v).erase w) := by
  have hmaps : ∀ f ∈ Mset G S, f v ∈ insert v (S.filter (fun w => G.Adj v w)) := by
    intro f hf
    obtain ⟨h1, h2⟩ := mem_Mset.mp hf
    by_cases hfv : f v = v
    · rw [hfv]; exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_filter.mpr ⟨?_, (h2 v hfv).2⟩)
      refine (h2 (f v) ?_).1
      rw [h1 v]; exact fun e => hfv e.symm
  have hnot : v ∉ S.filter (fun w => G.Adj v w) := by
    intro h
    exact G.loopless.irrefl v (mem_filter.mp h).2
  unfold mc
  rw [Finset.card_eq_sum_card_fiberwise hmaps, sum_insert hnot]
  congr 1
  · congr 1
    ext f
    rw [mem_filter, mem_Mset, mem_Mset]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun x hx => ⟨mem_erase.mpr ⟨?_, (h2 x hx).1⟩, (h2 x hx).2⟩⟩
      rintro rfl
      exact hx h3
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, fun x hx => ⟨(mem_erase.mp (h2 x hx).1).2, (h2 x hx).2⟩⟩, ?_⟩
      by_contra hne
      exact (mem_erase.mp (h2 v hne).1).1 rfl
  · refine sum_congr rfl fun w hw => ?_
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    have hvw : v ≠ w := G.ne_of_adj hadj
    refine Finset.card_bij' (fun f _ => Equiv.swap v w * f) (fun g _ => Equiv.swap v w * g)
      ?_ ?_ ?_ ?_
    · intro f hf
      obtain ⟨hf, hfv⟩ := mem_filter.mp hf
      obtain ⟨h1, h2⟩ := mem_Mset.mp hf
      have hfw : f w = v := by rw [← hfv]; exact h1 v
      have gv : (Equiv.swap v w * f) v = v := by
        rw [Equiv.Perm.mul_apply, hfv, Equiv.swap_apply_right]
      have gw : (Equiv.swap v w * f) w = w := by
        rw [Equiv.Perm.mul_apply, hfw, Equiv.swap_apply_left]
      have gx : ∀ x, x ≠ v → x ≠ w → (Equiv.swap v w * f) x = f x := by
        intro x hx1 hx2
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
        · intro h; apply hx2; rw [← hfw] at h; exact f.injective h
        · intro h; apply hx1; rw [← hfv] at h; exact f.injective h
      rw [mem_Mset]
      constructor
      · intro x
        by_cases hx1 : x = v
        · subst hx1; rw [gv, gv]
        by_cases hx2 : x = w
        · subst hx2; rw [gw, gw]
        rw [gx x hx1 hx2, gx (f x), h1 x]
        · intro h; apply hx2; rw [← hfw] at h; exact f.injective h
        · intro h; apply hx1; rw [← hfv] at h; exact f.injective h
      · intro x hx
        by_cases hx1 : x = v
        · subst hx1; exact absurd gv hx
        by_cases hx2 : x = w
        · subst hx2; exact absurd gw hx
        rw [gx x hx1 hx2] at hx ⊢
        exact ⟨mem_erase.mpr ⟨hx2, mem_erase.mpr ⟨hx1, (h2 x hx).1⟩⟩, (h2 x hx).2⟩
    · intro g hg
      obtain ⟨h1, h2⟩ := mem_Mset.mp hg
      have hgv : g v = v := by
        by_contra h
        exact (mem_erase.mp (mem_erase.mp (h2 v h).1).2).1 rfl
      have hgw : g w = w := by
        by_contra h
        exact (mem_erase.mp (h2 w h).1).1 rfl
      have fv : (Equiv.swap v w * g) v = w := by
        rw [Equiv.Perm.mul_apply, hgv, Equiv.swap_apply_left]
      have fw : (Equiv.swap v w * g) w = v := by
        rw [Equiv.Perm.mul_apply, hgw, Equiv.swap_apply_right]
      have fx : ∀ x, x ≠ v → x ≠ w → (Equiv.swap v w * g) x = g x := by
        intro x hx1 hx2
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
        · intro h; apply hx1; rw [← hgv] at h; exact g.injective h
        · intro h; apply hx2; rw [← hgw] at h; exact g.injective h
      rw [mem_filter, mem_Mset]
      refine ⟨⟨?_, ?_⟩, fv⟩
      · intro x
        by_cases hx1 : x = v
        · subst hx1; rw [fv, fw]
        by_cases hx2 : x = w
        · subst hx2; rw [fw, fv]
        rw [fx x hx1 hx2, fx (g x), h1 x]
        · intro h; apply hx1; rw [← hgv] at h; exact g.injective h
        · intro h; apply hx2; rw [← hgw] at h; exact g.injective h
      · intro x hx
        by_cases hx1 : x = v
        · subst hx1; rw [fv]; exact ⟨hv, hadj⟩
        by_cases hx2 : x = w
        · subst hx2; rw [fw]; exact ⟨hwS, hadj.symm⟩
        rw [fx x hx1 hx2] at hx ⊢
        exact ⟨(mem_erase.mp (mem_erase.mp (h2 x hx).1).2).2, (h2 x hx).2⟩
    · intro f _
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    · intro g _
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

lemma mc_union (G : SimpleGraph V) (B : Finset V) : ∀ (n : ℕ) (A : Finset V), A.card = n →
    Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) → mc G (A ∪ B) = mc G A * mc G B := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hn hd hno
    rcases A.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · rw [empty_union, mc_empty, one_mul]
    · have hvB : v ∉ B := disjoint_left.mp hd hv
      rw [mc_rec G (A ∪ B) v (mem_union_left _ hv), mc_rec G A v hv, add_mul, sum_mul]
      have e1 : (A ∪ B).erase v = A.erase v ∪ B := by
        rw [erase_union_distrib, erase_eq_of_notMem hvB]
      have hf : (A ∪ B).filter (fun w => G.Adj v w) = A.filter (fun w => G.Adj v w) := by
        ext w
        rw [mem_filter, mem_filter, mem_union]
        constructor
        · rintro ⟨h | h, hadj⟩
          · exact ⟨h, hadj⟩
          · exact absurd hadj (hno v hv w h)
        · rintro ⟨h, hadj⟩; exact ⟨Or.inl h, hadj⟩
      have hlt : (A.erase v).card < n := by
        rw [card_erase_of_mem hv, hn]
        have := card_pos.mpr ⟨v, hv⟩
        omega
      rw [e1, hf]
      congr 1
      · exact ih _ hlt _ rfl (disjoint_of_subset_left (erase_subset _ _) hd)
          (fun a ha b hb => hno a (mem_of_mem_erase ha) b hb)
      · refine sum_congr rfl fun w hw => ?_
        have hwA := (mem_filter.mp hw).1
        have hwB : w ∉ B := disjoint_left.mp hd hwA
        have e2 : (A.erase v ∪ B).erase w = (A.erase v).erase w ∪ B := by
          rw [erase_union_distrib, erase_eq_of_notMem hwB]
        rw [e2]
        refine ih _ (lt_of_le_of_lt (card_le_card (erase_subset _ _)) hlt) _ rfl
          (disjoint_of_subset_left ((erase_subset _ _).trans (erase_subset _ _)) hd)
          (fun a ha b hb => hno a (mem_of_mem_erase (mem_of_mem_erase ha)) b hb)

/-- the subgraph attached to a permutation -/
def toSub (G : SimpleGraph V) (f : Equiv.Perm V) : G.Subgraph where
  verts := {v | G.Adj v (f v) ∧ f (f v) = v}
  Adj v w := f v = w ∧ f w = v ∧ G.Adj v w
  adj_sub h := h.2.2
  edge_vert := by
    rintro v w ⟨h1, h2, h3⟩
    refine ⟨?_, ?_⟩
    · rw [h1]; exact h3
    · rw [h1, h2]
  symm := by
    constructor
    rintro v w ⟨h1, h2, h3⟩
    exact ⟨h2, h1, h3.symm⟩

lemma ncard_matchings (G : SimpleGraph V) :
    {M : G.Subgraph | M.IsMatching}.ncard = mc G univ := by
  classical
  have himg : {M : G.Subgraph | M.IsMatching} = toSub G '' (Mset G univ : Set (Equiv.Perm V)) := by
    ext M
    constructor
    · intro hM
      have hM' : ∀ v, v ∈ M.verts → ∃! w, M.Adj v w := fun v hv => hM hv
      let φ : V → V := fun v => if h : v ∈ M.verts then (hM' v h).choose else v
      have hφ1 : ∀ v, v ∈ M.verts → M.Adj v (φ v) := by
        intro v hv
        simp only [φ, hv, dif_pos]
        exact (hM' v hv).choose_spec.1
      have hφ0 : ∀ v, v ∉ M.verts → φ v = v := by
        intro v hv
        simp only [φ, hv, dif_neg, not_false_eq_true]
      have hφu : ∀ v w, M.Adj v w → φ v = w := by
        intro v w h
        have hv := M.edge_vert h
        exact (hM' v hv).unique (hφ1 v hv) h
      have hinv : Function.Involutive φ := by
        intro v
        by_cases hv : v ∈ M.verts
        · exact hφu _ _ (hφ1 v hv).symm
        · rw [hφ0 v hv, hφ0 v hv]
      refine ⟨hinv.toPerm, ?_, ?_⟩
      · rw [Finset.mem_coe, mem_Mset]
        refine ⟨fun v => hinv v, fun v hv => ⟨mem_univ _, ?_⟩⟩
        by_cases hv' : v ∈ M.verts
        · exact M.adj_sub (hφ1 v hv')
        · exact absurd (hφ0 v hv') hv
      · ext v w
        · show G.Adj v (φ v) ∧ φ (φ v) = v ↔ v ∈ M.verts
          constructor
          · rintro ⟨h, _⟩
            by_contra hv
            rw [hφ0 v hv] at h
            exact G.loopless.irrefl v h
          · intro hv
            exact ⟨M.adj_sub (hφ1 v hv), hinv v⟩
        · show φ v = w ∧ φ w = v ∧ G.Adj v w ↔ M.Adj v w
          constructor
          · rintro ⟨h1, h2, h3⟩
            by_cases hv : v ∈ M.verts
            · rw [← h1]; exact hφ1 v hv
            · rw [hφ0 v hv] at h1
              subst h1
              exact absurd h3 (G.loopless.irrefl v)
          · intro h
            exact ⟨hφu _ _ h, hφu _ _ h.symm, M.adj_sub h⟩
    · rintro ⟨f, hf, rfl⟩
      rw [Finset.mem_coe, mem_Mset] at hf
      obtain ⟨h1, h2⟩ := hf
      rintro v ⟨hv1, hv2⟩
      refine ⟨f v, ⟨rfl, h1 v, hv1⟩, ?_⟩
      rintro w ⟨hw, _⟩
      exact hw.symm
  rw [himg, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  · rfl
  · intro f hf g hg hfg
    rw [Finset.mem_coe, mem_Mset] at hf hg
    have key : ∀ f g : Equiv.Perm V, (∀ v, f (f v) = v) → (∀ v, f v ≠ v → v ∈ univ ∧ G.Adj v (f v)) →
        toSub G f = toSub G g → ∀ v, f v ≠ v → f v = g v := by
      intro f g h1 h2 h v hv
      have hadj : (toSub G f).Adj v (f v) := ⟨rfl, h1 v, (h2 v hv).2⟩
      rw [h] at hadj
      exact hadj.1.symm
    ext v
    by_cases hv : f v = v
    · by_cases hv' : g v = v
      · rw [hv, hv']
      · exact (key g f hg.1 hg.2 hfg.symm v hv').symm
    · exact key f g hf.1 hf.2 hfg v hv

end count

section graph

/-- relation on labels: path `1..n`, hub `0` joined to `U` and to everything above `n` -/
def rel (n : ℕ) (U : Finset ℕ) (a b : ℕ) : Prop :=
  (1 ≤ a ∧ a + 1 = b ∧ b ≤ n) ∨ (a = 0 ∧ (b ∈ U ∨ n < b))

def hubG (n J : ℕ) (U : Finset ℕ) (hU : U ⊆ Icc 1 n) : SimpleGraph (Fin (n + 1 + J)) where
  Adj a b := rel n U a.val b.val ∨ rel n U b.val a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro a h
    have h' : rel n U a.val a.val := h.elim id id
    rcases h' with ⟨_, h2, _⟩ | ⟨h1, h2 | h2⟩
    · omega
    · have := mem_Icc.mp (hU h2); omega
    · omega⟩

def seg (M a l : ℕ) : Finset (Fin M) := univ.filter (fun v => a ≤ v.val ∧ v.val < a + l)

lemma mem_seg {M a l : ℕ} {v : Fin M} : v ∈ seg M a l ↔ a ≤ v.val ∧ v.val < a + l := by
  simp [seg]

variable {n J : ℕ} {U : Finset ℕ} {hU : U ⊆ Icc 1 n}

lemma adj_iff {v w : Fin (n + 1 + J)} :
    (hubG n J U hU).Adj v w ↔ rel n U v.val w.val ∨ rel n U w.val v.val := Iff.rfl

/-- between positive labels, adjacency is being consecutive on the path -/
lemma adj_pos {v w : Fin (n + 1 + J)} (hv : 1 ≤ v.val) (hw : 1 ≤ w.val) :
    (hubG n J U hU).Adj v w ↔
      (v.val + 1 = w.val ∧ w.val ≤ n) ∨ (w.val + 1 = v.val ∧ v.val ≤ n) := by
  rw [adj_iff]
  unfold rel
  constructor
  · rintro ((⟨_, h2, h3⟩ | ⟨h1, _⟩) | (⟨_, h2, h3⟩ | ⟨h1, _⟩))
    · exact Or.inl ⟨h2, h3⟩
    · omega
    · exact Or.inr ⟨h2, h3⟩
    · omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (Or.inl ⟨hv, h1, h2⟩)
    · exact Or.inr (Or.inl ⟨hw, h1, h2⟩)

lemma mc_seg (a : ℕ) (ha : 1 ≤ a) : ∀ l : ℕ, a + l ≤ n + 1 →
    mc (hubG n J U hU) (seg (n + 1 + J) a l) = Nat.fib (l + 1) := by
  classical
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    match l, ih with
    | 0, _ =>
      intro _
      have : seg (n + 1 + J) a 0 = ∅ := by
        ext v; rw [mem_seg]; simp
      rw [this, mc_empty]; simp
    | 1, _ =>
      intro hl
      rw [mc_drop _ _ ∅ (empty_subset _), mc_empty]
      · simp
      · intro x hx _ y hy
        rw [mem_seg] at hx hy
        rw [adj_pos (by omega) (by omega)]
        omega
    | l + 2, ih =>
      intro hl
      let v : Fin (n + 1 + J) := ⟨a + l + 1, by omega⟩
      let w : Fin (n + 1 + J) := ⟨a + l, by omega⟩
      have hv : v ∈ seg (n + 1 + J) a (l + 2) := by
        rw [mem_seg]; show a ≤ a + l + 1 ∧ a + l + 1 < a + (l + 2); omega
      rw [mc_rec _ _ v hv]
      have e1 : (seg (n + 1 + J) a (l + 2)).erase v = seg (n + 1 + J) a (l + 1) := by
        ext x
        rw [mem_erase, mem_seg, mem_seg, Ne, Fin.ext_iff]
        show (¬ x.val = a + l + 1 ∧ _) ↔ _
        omega
      have e2 : (seg (n + 1 + J) a (l + 2)).filter (fun y => (hubG n J U hU).Adj v y) = {w} := by
        ext x
        rw [mem_filter, mem_seg, mem_singleton, Fin.ext_iff]
        show _ ↔ x.val = a + l
        constructor
        · rintro ⟨hx, hadj⟩
          rw [adj_pos (by show 1 ≤ a + l + 1; omega) (by omega)] at hadj
          have hvv : v.val = a + l + 1 := rfl
          omega
        · intro hx
          refine ⟨by omega, ?_⟩
          rw [adj_pos (by show 1 ≤ a + l + 1; omega) (by omega)]
          have hvv : v.val = a + l + 1 := rfl
          right
          omega
      have e3 : (seg (n + 1 + J) a (l + 1)).erase w = seg (n + 1 + J) a l := by
        ext x
        rw [mem_erase, mem_seg, mem_seg, Ne, Fin.ext_iff]
        show (¬ x.val = a + l ∧ _) ↔ _
        omega
      rw [e1, e2, sum_singleton, e3, ih (l + 1) (by omega) (by omega), ih l (by omega) (by omega),
        Nat.fib_add_two (n := l + 1), add_comm]

lemma mc_hub : mc (hubG n J U hU) univ =
    Nat.fib (n + 1) + (∑ j ∈ U, Nat.fib j * Nat.fib (n + 1 - j) + J * Nat.fib (n + 1)) := by
  classical
  let z : Fin (n + 1 + J) := ⟨0, by omega⟩
  have hz : ∀ x : Fin (n + 1 + J), x ≠ z ↔ 1 ≤ x.val := by
    intro x
    rw [Ne, Fin.ext_iff]
    show ¬ x.val = 0 ↔ _
    omega
  rw [mc_rec _ univ z (mem_univ _)]
  congr 1
  · rw [mc_drop _ _ (seg (n + 1 + J) 1 n), mc_seg 1 (le_refl _) n (by omega)]
    · intro x hx
      rw [mem_seg] at hx
      exact mem_erase.mpr ⟨(hz x).mpr hx.1, mem_univ _⟩
    · intro x hx hx' y hy
      have h1 := (hz x).mp (mem_erase.mp hx).1
      have h2 := (hz y).mp (mem_erase.mp hy).1
      rw [mem_seg] at hx'
      rw [adj_pos h1 h2]
      omega
  · let g : ℕ → ℕ := fun w => if w ≤ n then Nat.fib w * Nat.fib (n + 1 - w) else Nat.fib (n + 1)
    have hadjz : ∀ w : Fin (n + 1 + J), (hubG n J U hU).Adj z w ↔ (w.val ∈ U ∨ n < w.val) := by
      intro w
      rw [adj_iff]
      unfold rel
      constructor
      · rintro ((⟨h1, _⟩ | ⟨_, h2⟩) | (⟨_, h2, _⟩ | ⟨h1, h2 | h2⟩))
        · exact absurd h1 (by show ¬ 1 ≤ 0; omega)
        · exact h2
        · exact absurd h2 (by show ¬ _ = 0; omega)
        · have := mem_Icc.mp (hU h2)
          exact absurd this.1 (by show ¬ 1 ≤ 0; omega)
        · exact absurd h2 (by show ¬ n < 0; omega)
      · intro h
        exact Or.inl (Or.inr ⟨rfl, h⟩)
    have hterm : ∀ w ∈ univ.filter (fun w => (hubG n J U hU).Adj z w),
        mc (hubG n J U hU) ((univ.erase z).erase w) = g w.val := by
      intro w hw
      have hw' := (hadjz w).mp (mem_filter.mp hw).2
      by_cases hwn : w.val ≤ n
      · have hwU : w.val ∈ U := by
          rcases hw' with h | h
          · exact h
          · omega
        have hw1 := (mem_Icc.mp (hU hwU)).1
        have hg : g w.val = Nat.fib w.val * Nat.fib (n + 1 - w.val) := by
          simp only [g, hwn, if_true]
        rw [hg, mc_drop _ _ (seg (n + 1 + J) 1 (w.val - 1) ∪ seg (n + 1 + J) (w.val + 1) (n - w.val)),
          mc_union _ _ _ _ rfl, mc_seg 1 (le_refl _) _ (by omega), mc_seg _ (by omega) _ (by omega)]
        · have e1 : w.val - 1 + 1 = w.val := by omega
          have e2 : n - w.val + 1 = n + 1 - w.val := by omega
          rw [e1, e2]
        · rw [disjoint_left]
          intro x hx hy
          rw [mem_seg] at hx hy
          omega
        · intro x hx y hy
          rw [mem_seg] at hx hy
          rw [adj_pos (by omega) (by omega)]
          omega
        · intro x hx
          rw [mem_union, mem_seg, mem_seg] at hx
          refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨(hz x).mpr (by omega), mem_univ _⟩⟩
          rw [Ne, Fin.ext_iff]
          omega
        · intro x hx hx' y hy
          have hx2 := mem_erase.mp hx
          have hy2 := mem_erase.mp hy
          have h1 := (hz x).mp (mem_erase.mp hx2.2).1
          have h2 := (hz y).mp (mem_erase.mp hy2.2).1
          have h3 := hx2.1
          have h4 := hy2.1
          rw [Ne, Fin.ext_iff] at h3 h4
          rw [mem_union, mem_seg, mem_seg] at hx'
          rw [adj_pos h1 h2]
          omega
      · have hg : g w.val = Nat.fib (n + 1) := by
          simp only [g, hwn, if_false]
        rw [hg, mc_drop _ _ (seg (n + 1 + J) 1 n), mc_seg 1 (le_refl _) n (by omega)]
        · intro x hx
          rw [mem_seg] at hx
          refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨(hz x).mpr hx.1, mem_univ _⟩⟩
          rw [Ne, Fin.ext_iff]
          omega
        · intro x hx hx' y hy
          have h1 := (hz x).mp (mem_erase.mp (mem_erase.mp hx).2).1
          have h2 := (hz y).mp (mem_erase.mp (mem_erase.mp hy).2).1
          rw [mem_seg] at hx'
          rw [adj_pos h1 h2]
          omega
    rw [sum_congr rfl hterm]
    have e1 : ∑ w ∈ univ.filter (fun w => (hubG n J U hU).Adj z w), g w.val =
        ∑ w ∈ U ∪ Ico (n + 1) (n + 1 + J), g w := by
      symm
      refine sum_nbij' (fun w => if h : w < n + 1 + J then (⟨w, h⟩ : Fin (n + 1 + J)) else z)
        (fun w => w.val) ?_ ?_ ?_ ?_ ?_
      · intro w hw
        have hlt : w < n + 1 + J := by
          rcases mem_union.mp hw with h | h
          · have := mem_Icc.mp (hU h); omega
          · exact (mem_Ico.mp h).2
        rw [dif_pos hlt, mem_filter, hadjz]
        refine ⟨mem_univ _, ?_⟩
        rcases mem_union.mp hw with h | h
        · exact Or.inl h
        · exact Or.inr (mem_Ico.mp h).1
      · intro w hw
        have := (hadjz w).mp (mem_filter.mp hw).2
        rw [mem_union, mem_Ico]
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, w.isLt⟩
      · intro w hw
        have hlt : w < n + 1 + J := by
          rcases mem_union.mp hw with h | h
          · have := mem_Icc.mp (hU h); omega
          · exact (mem_Ico.mp h).2
        simp only [dif_pos hlt]
      · intro w _
        simp only [w.isLt, dif_pos]
      · intro w hw
        have hlt : w < n + 1 + J := by
          rcases mem_union.mp hw with h | h
          · have := mem_Icc.mp (hU h); omega
          · exact (mem_Ico.mp h).2
        simp only [dif_pos hlt]
    have hdisj : Disjoint U (Ico (n + 1) (n + 1 + J)) := by
      rw [disjoint_left]
      intro x hx hy
      have h1 := mem_Icc.mp (hU hx)
      have h2 := mem_Ico.mp hy
      omega
    rw [e1, sum_union hdisj]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      have := mem_Icc.mp (hU hj)
      simp only [g, this.2, if_true]
    · rw [sum_congr rfl (g := fun _ => Nat.fib (n + 1)), sum_const, Nat.card_Ico, smul_eq_mul]
      · congr 1; omega
      · intro w hw
        have := mem_Ico.mp hw
        have hn : ¬ w ≤ n := by omega
        simp only [g, hn, if_false]

end graph

lemma fib_mul_le (m j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ m) : Nat.fib j * Nat.fib (m - j) ≤ Nat.fib m := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, m = i + l + 1 := ⟨m - (i + 1), by omega⟩
  have e : i + l + 1 - (i + 1) = l := by omega
  rw [e, Nat.fib_add]
  have : Nat.fib l ≤ Nat.fib (l + 1) := Nat.fib_le_fib_succ
  nlinarith [Nat.zero_le (Nat.fib i * Nat.fib l), Nat.mul_le_mul_left (Nat.fib (i + 1)) this]

lemma two_pow_le_fib (k : ℕ) : 2 ^ k ≤ Nat.fib (2 * k + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Nat.fib (2 * (k + 1) + 2) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) :=
      Nat.fib_add_two (n := 2 * k + 2)
    have h2 : Nat.fib (2 * k + 2) ≤ Nat.fib (2 * k + 3) := Nat.fib_le_fib_succ
    rw [pow_succ]
    omega

lemma catalan_le (n : ℕ) : catalan n ≤ 4 ^ n := by
  rw [catalan_eq_centralBinom_div]
  refine (Nat.div_le_self _ _).trans ?_
  have h := Nat.choose_le_two_pow (2 * n) n
  rw [Nat.centralBinom_eq_two_mul_choose]
  calc (2 * n).choose n ≤ 2 ^ (2 * n) := h
    _ = 4 ^ n := by rw [pow_mul]; norm_num

/-- every `N ≥ 2` with `N ≤ 2^q` is a matching count on at most `8 q + 14` vertices -/
lemma realize (N q : ℕ) (hN : 2 ≤ N) (hq : N ≤ 2 ^ q) :
    ∃ (M : ℕ) (G : SimpleGraph (Fin M)), M ≤ 8 * q + 14 ∧ mc G univ = N := by
  let P : ℕ → Prop := fun k => (2 * k + 2) * Nat.fib (2 * k + 2) ≤ N
  have hP0 : P 0 := by
    show (2 * 0 + 2) * Nat.fib (2 * 0 + 2) ≤ N
    simpa using hN
  have hPle : ∀ k, P k → k ≤ q := by
    intro k hk
    have h1 := two_pow_le_fib k
    have h2 : Nat.fib (2 * k + 2) ≤ (2 * k + 2) * Nat.fib (2 * k + 2) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h3 : 2 ^ k ≤ 2 ^ q := h1.trans (h2.trans (hk.trans hq))
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h3
  obtain ⟨k, hk, hkn⟩ : ∃ k, P k ∧ ¬ P (k + 1) := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ k, P k := by
      intro k
      induction k with
      | zero => exact hP0
      | succ k ih => exact hcon k ih
    have := hPle (q + 1) (hall _)
    omega
  have hkq := hPle k hk
  set h := Nat.fib (2 * k + 2) with hh
  have hpos : 0 < h := Nat.fib_pos.mpr (by omega)
  obtain ⟨U, hU, hres⟩ := residues k (2 * k + 2) rfl (N : ZMod (Nat.fib (2 * k + 2)))
  set D := ∑ j ∈ U, Nat.fib j * Nat.fib (2 * k + 2 - j) with hD
  have hDle : D ≤ (2 * k + 1) * h := by
    calc D ≤ ∑ j ∈ U, h := by
          refine sum_le_sum fun j hj => ?_
          have := mem_Icc.mp (hU hj)
          exact fib_mul_le _ _ this.1 (by omega)
      _ ≤ ∑ j ∈ Icc 1 (2 * k + 1), h := sum_le_sum_of_subset hU
      _ = (2 * k + 1) * h := by rw [sum_const, Nat.card_Icc, smul_eq_mul]; simp
  have hkN : (2 * k + 2) * h ≤ N := hk
  have hsum : h + D ≤ N := by nlinarith
  have hmod : D ≡ N [MOD h] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hres
  have hdvd : h ∣ N - (h + D) := by
    have h1 : h ∣ N - D := (Nat.modEq_iff_dvd' (by omega)).mp hmod
    have h2 : N - (h + D) = N - D - h := by omega
    rw [h2]
    exact Nat.dvd_sub h1 (dvd_refl h)
  obtain ⟨J, hJ⟩ := hdvd
  refine ⟨2 * k + 1 + 1 + J, hubG (2 * k + 1) J U hU, ?_, ?_⟩
  · have hkn' : N < (2 * (k + 1) + 2) * Nat.fib (2 * (k + 1) + 2) := not_le.mp hkn
    have hf : Nat.fib (2 * (k + 1) + 2) ≤ 3 * h := by
      have h1 : Nat.fib (2 * (k + 1) + 2) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) :=
        Nat.fib_add_two (n := 2 * k + 2)
      have h2 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) :=
        Nat.fib_add_two (n := 2 * k + 1)
      have h3 : Nat.fib (2 * k + 1) ≤ Nat.fib (2 * k + 2) := Nat.fib_le_fib_succ
      omega
    have h4 : h * J < h * (3 * (2 * k + 4)) := by
      calc h * J ≤ N := by omega
        _ < (2 * (k + 1) + 2) * Nat.fib (2 * (k + 1) + 2) := hkn'
        _ ≤ (2 * (k + 1) + 2) * (3 * h) := Nat.mul_le_mul_left _ hf
        _ = h * (3 * (2 * k + 4)) := by ring
    have h5 : J < 3 * (2 * k + 4) := Nat.lt_of_mul_lt_mul_left h4
    omega
  · rw [mc_hub]
    show h + (D + J * h) = N
    have : J * h = h * J := mul_comm _ _
    omega

theorem final : ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
        m ≤ C * n ∧ {M : G.Subgraph | M.IsMatching}.ncard = catalan n := by
  refine ⟨30, by norm_num, fun n hn => ?_⟩
  by_cases h2 : 2 ≤ catalan n
  · have hq : catalan n ≤ 2 ^ (2 * n) := by
      have := catalan_le n
      rwa [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
    obtain ⟨M, G, hM, hG⟩ := realize (catalan n) (2 * n) h2 hq
    exact ⟨M, G, by omega, by rw [ncard_matchings, hG]⟩
  · have hpos : 0 < catalan n := by
      have h := succ_mul_catalan_eq_centralBinom n
      have h' := Nat.centralBinom_pos n
      rcases Nat.eq_zero_or_pos (catalan n) with h0 | h0
      · rw [h0] at h; omega
      · exact h0
    refine ⟨0, ⊥, by omega, ?_⟩
    rw [ncard_matchings, show (univ : Finset (Fin 0)) = ∅ from rfl, mc_empty]
    omega
end OMA443

theorem OMA.solution : type_of% @OMA.S_mo_443258.main :=
  OMA443.final
