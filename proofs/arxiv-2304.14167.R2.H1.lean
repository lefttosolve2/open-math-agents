import OMAReductions.R_arxiv_2304_14167_R2

/-!
# Proof of Step H1 of `arxiv-2304.14167.R2`

We prove that if `F` is a sum-intersecting family of subsets of `Finset.Icc 1 n`
containing a 4-element member `A ∈ F`, then `4 * F.card ≤ 2 ^ n`.

## Proof Outline

1. Write `A = {a < b < c < d} ⊆ Finset.Icc 1 n` and `H = (Finset.Icc 1 n) \ A`.
   Every `B ∈ F` satisfies `B ∩ A ∈ Valid(A)` (sets containing `x + y = z`).
2. **Case 1 (`¬ (b = 2 * a ∧ c = 4 * a ∧ d = 8 * a)`):**
   `A` contains at most `2` doubling pairs `{x, 2x}`, so `Valid(A)` contains at most `2`
   sets of size `2`. Pairing each `C ⊆ H` with `H \ C`, the fibers
   `L(C) = {S ⊆ A | S ∪ C ∈ F}` and `R(C) = {T ⊆ A | T ∪ (H \ C) ∈ F}` satisfy
   `S ∩ T ∈ Valid(A)` for all `S ∈ L(C)` and `T ∈ R(C)`. We prove `L(C).card + R(C).card ≤ 8`
   for every `C ⊆ H`, which sums to `2 * F.card ≤ 8 * 2 ^ (n - 4)`, i.e., `4 * F.card ≤ 2 ^ n`.
3. **Case 2 (`b = 2 * a ∧ c = 4 * a ∧ d = 8 * a`):**
   `Valid(A)` has `8` sets: `A` itself plus `7` proper subsets forming a `12`-edge
   non-sum-intersecting graph.
   - All `12` edges satisfy the complement pairing bound `p_i + p_j ≤ 1`.
   - Combining the complement Walsh-Hadamard identity (`S' = ∅`) with Erdős's sum-free
     distribution `S_a = {x | m + 1 ≤ (a * x) % pr ≤ 2 * m + 1}` (for a prime
     `pr = 3 * m + 2 > 1200 * n^2 + 1200` obtained via `3 * k! - 1`) subtracts out half
     the eigenvalue range `α(T) ∈ [0, c]`, turning `c` into `c_eff = c / (2 - c)`.
   - On edge `(0, 2)` (`{a, 2a} ∩ {4a, 8a} = ∅`): `c = 2/3` gives `c_eff = 1/2`, i.e.,
     `p0 + p2 + 3 * p0 * p2 ≤ 1`.
   - On the `6` edges whose intersection is `{2a}` or `{4a}` (neither `u/2` nor `2u` lies
     in `H`): conditioning on `u ∈ S_a` prevents all mixed sums with `u`, and elementary
     interval counting proves `P(x ∈ S_a | u ∈ S_a) ≥ 19/100` for every `x ∈ H`, giving
     `c = 81/100`, `c_eff = 81/119 ≤ 7/10`, i.e., `49 * p_i + 49 * p_j + 51 * p_i * p_j ≤ 49`.
   - A 3-piece linear relaxation of `49*x + 49*y + 51*x*y ≤ 49` at knots `1/3, 1/2` and
     2-piece relaxation of `x + y + 3*x*y ≤ 1` at `1/3` closes `∑_{i=0..6} p_i ≤ 3`
     across all `27` regions of `(p0, p1, p2)` by pure `linarith`, yielding `4 * F.card ≤ 2 ^ n`.
-/

namespace Arxiv230414167R2H1Proof

open Finset
open OMA.S_arxiv_2304_14167

/-- A finite set of naturals contains a sum `x + y = z`. -/
def HasSum (S : Finset ℕ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x + y = z

instance (S : Finset ℕ) : Decidable (HasSum S) := by
  unfold HasSum
  infer_instance

/-- A finite set of naturals is sum-free. -/
def IsSumFree (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S

lemma hasSum_mono {S T : Finset ℕ} (hST : S ⊆ T) (h : HasSum S) : HasSum T := by
  rcases h with ⟨x, hx, y, hy, z, hz, hxyz⟩
  exact ⟨x, hST hx, y, hST hy, z, hST hz, hxyz⟩

lemma not_hasSum_of_isSumFree {S : Finset ℕ} (h : IsSumFree S) : ¬ HasSum S := by
  rintro ⟨x, hx, y, hy, z, hz, hxyz⟩
  exact h x hx y hy (hxyz ▸ hz)

lemma isSumFree_subset {S T : Finset ℕ} (hST : S ⊆ T) (hT : IsSumFree T) : IsSumFree S :=
  fun x hx y hy hxy => hT x (hST hx) y (hST hy) (hST hxy)

/-! ### Part 1: Combinatorial bound on `Fin 4` for Case 1 (`≤ 2` valid pairs) -/

/-- If `V ⊆ P(Fin 4)` has no sets of size `≤ 1` and at most `2` sets of size `2`,
then any two subfamilies `L, R ⊆ V` whose pairwise intersections all lie in `V`
satisfy `L.card + R.card ≤ 8`. -/
private lemma pair_bound_fin4 (V L R : Finset (Finset (Fin 4)))
    (hV2 : ∀ S ∈ V, 2 ≤ S.card)
    (hP2 : (V.filter (fun S => S.card = 2)).card ≤ 2)
    (hLV : L ⊆ V) (hRV : R ⊆ V)
    (hinter : ∀ S ∈ L, ∀ T ∈ R, S ∩ T ∈ V) :
    L.card + R.card ≤ 8 := by
  have hV_card : V.card ≤ 7 := by
    have hVsub : V ⊆ (V.filter (fun S => S.card = 2)) ∪
        ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S => 3 ≤ S.card)) := by
      intro S hS
      rw [mem_union, mem_filter, mem_filter]
      have := hV2 S hS
      by_cases h2 : S.card = 2
      · exact Or.inl ⟨hS, h2⟩
      · exact Or.inr ⟨mem_univ S, by omega⟩
    have h34 : ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S => 3 ≤ S.card)).card = 5 := by
      decide
    calc V.card
        ≤ ((V.filter (fun S => S.card = 2)) ∪
            ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S => 3 ≤ S.card))).card :=
          card_le_card hVsub
      _ ≤ (V.filter (fun S => S.card = 2)).card +
            ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S => 3 ≤ S.card)).card :=
          card_union_le _ _
      _ ≤ 2 + 5 := by omega
      _ = 7 := rfl
  have hasym : ∀ A B : Finset (Finset (Fin 4)), A ⊆ V → B ⊆ V →
      (∀ S ∈ A, ∀ T ∈ B, S ∩ T ∈ V) → 5 ≤ B.card → A.card + B.card ≤ 8 := by
    intro A B hAV hBV hAB hB5
    let P := V.filter (fun S => S.card = 2)
    have hA3 : ∀ S ∈ A, 3 ≤ S.card := by
      intro S hS
      have hS2 := hV2 S (hAV hS)
      by_contra hlt
      have hSc : S.card = 2 := by omega
      have hBsub : B ⊆ (Finset.univ : Finset (Finset (Fin 4))).filter (fun T => S ⊆ T) := by
        intro T hT
        rw [mem_filter]
        refine ⟨mem_univ T, ?_⟩
        have hST : S ∩ T ∈ V := hAB S hS T hT
        have hST2 : 2 ≤ (S ∩ T).card := hV2 _ hST
        have heq : S ∩ T = S := eq_of_subset_of_card_le inter_subset_left (by omega)
        exact inter_eq_left.mp heq
      have hsup4 : ∀ S0 : Finset (Fin 4), S0.card = 2 →
          ((Finset.univ : Finset (Finset (Fin 4))).filter (fun T => S0 ⊆ T)).card = 4 := by
        decide
      have hle4 : B.card ≤ 4 := (card_le_card hBsub).trans (hsup4 S hSc).le
      omega
    have herase_info : ∀ u : Fin 4, Finset.univ.erase u ∈ A →
        (∀ Q ∈ P, u ∉ Q) ∧ P.card = 2 ∧ B.card ≤ 6 := by
      intro u huA
      let Pu := P.filter (fun Q => u ∉ Q)
      have hBsub : B ⊆ ({Finset.univ, Finset.univ.erase u} : Finset (Finset (Fin 4))) ∪
          (Pu ∪ Pu.image (insert u)) := by
        intro T hT
        have hIT : (Finset.univ.erase u) ∩ T ∈ V := hAB _ huA T hT
        have hITeq : (Finset.univ.erase u) ∩ T = T.erase u := by
          ext x; simp
        rw [hITeq] at hIT
        have hTe_card : 2 ≤ (T.erase u).card := hV2 _ hIT
        have hTe_le : (T.erase u).card ≤ 3 := by
          have : T.erase u ⊆ Finset.univ.erase u := erase_subset_erase u (subset_univ T)
          have h3 : (Finset.univ.erase u).card = 3 := by
            rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
          exact (card_le_card this).trans h3.le
        by_cases h3 : (T.erase u).card = 3
        · have heq : T.erase u = Finset.univ.erase u :=
            eq_of_subset_of_card_le (erase_subset_erase u (subset_univ T)) (by
              rw [h3, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin])
          apply mem_union_left
          by_cases huT : u ∈ T
          · have hTu : T = Finset.univ := by
              rw [← insert_erase huT, heq, insert_erase (mem_univ u)]
            simp [hTu]
          · have hTu : T = Finset.univ.erase u := by
              rw [← erase_eq_of_notMem huT, heq]
            simp [hTu]
        · have h2 : (T.erase u).card = 2 := by omega
          have hmemPu : T.erase u ∈ Pu :=
            mem_filter.mpr ⟨mem_filter.mpr ⟨hIT, h2⟩, notMem_erase u T⟩
          apply mem_union_right
          by_cases huT : u ∈ T
          · apply mem_union_right
            exact mem_image.mpr ⟨T.erase u, hmemPu, insert_erase huT⟩
          · apply mem_union_left
            rwa [erase_eq_of_notMem huT] at hmemPu
      have hB_le : B.card ≤ 2 + 2 * Pu.card := by
        calc B.card
            ≤ (({Finset.univ, Finset.univ.erase u} : Finset (Finset (Fin 4))) ∪
                (Pu ∪ Pu.image (insert u))).card := card_le_card hBsub
          _ ≤ ({Finset.univ, Finset.univ.erase u} : Finset (Finset (Fin 4))).card +
                (Pu ∪ Pu.image (insert u)).card := card_union_le _ _
          _ ≤ 2 + (Pu.card + (Pu.image (insert u)).card) := by
              have hpair : ({Finset.univ, Finset.univ.erase u} : Finset (Finset (Fin 4))).card ≤ 2 :=
                card_le_two
              have hu := card_union_le Pu (Pu.image (insert u))
              omega
          _ ≤ 2 + (Pu.card + Pu.card) := by
              have := card_image_le (f := insert u) (s := Pu)
              omega
          _ = 2 + 2 * Pu.card := by omega
      have hPu_le : Pu.card ≤ P.card := card_filter_le _ _
      have hP_le2 : P.card ≤ 2 := hP2
      have hPu2 : Pu.card = 2 := by omega
      have hP_eq : P.card = 2 := by omega
      have hPu_eq : Pu = P := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      refine ⟨fun Q hQ => ?_, hP_eq, by omega⟩
      rw [← hPu_eq] at hQ
      exact (mem_filter.mp hQ).2
    by_cases h3A : ∃ u : Fin 4, Finset.univ.erase u ∈ A
    · rcases h3A with ⟨u, huA⟩
      obtain ⟨hPu, hPcard, hB6⟩ := herase_info u huA
      have hAsub : A ⊆ {Finset.univ, Finset.univ.erase u} := by
        intro S hS
        have hSc : 3 ≤ S.card := hA3 S hS
        have hSle : S.card ≤ 4 := by
          simpa using card_le_univ S
        by_cases h4 : S.card = 4
        · have : S = Finset.univ := eq_univ_of_card S (by simpa using h4)
          simp [this]
        · have hSc3 : S.card = 3 := by omega
          have hne : Sᶜ.Nonempty := by
            rw [← card_pos, card_compl, Fintype.card_fin]
            omega
          rcases hne with ⟨v, hv⟩
          have hvnot : v ∉ S := mem_compl.mp hv
          have hSv : S = Finset.univ.erase v := by
            apply eq_of_subset_of_card_le
            · intro x hx
              exact mem_erase.mpr ⟨fun hxv => hvnot (hxv ▸ hx), mem_univ x⟩
            · rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, hSc3]
          rw [hSv] at hS
          have hvu : v = u := by
            by_contra hne_vu
            obtain ⟨hPv, _, _⟩ := herase_info v hS
            have hsub2 : ∀ Q ∈ P, Q = (Finset.univ.erase u).erase v := by
              intro Q hQ
              have hQu := hPu Q hQ
              have hQv := hPv Q hQ
              have hQc : Q.card = 2 := (mem_filter.mp hQ).2
              apply eq_of_subset_of_card_le
              · intro x hx
                exact mem_erase.mpr ⟨fun hxv => hQv (hxv ▸ hx),
                  mem_erase.mpr ⟨fun hxu => hQu (hxu ▸ hx), mem_univ x⟩⟩
              · rw [card_erase_of_mem (mem_erase.mpr ⟨hne_vu, mem_univ v⟩),
                    card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin, hQc]
            have hPsub1 : P ⊆ {(Finset.univ.erase u).erase v} := fun Q hQ =>
              mem_singleton.mpr (hsub2 Q hQ)
            have := card_le_card hPsub1
            rw [card_singleton] at this
            omega
          simp [hSv, hvu]
      have hA2 : A.card ≤ 2 := (card_le_card hAsub).trans card_le_two
      omega
    · push Not at h3A
      have hAsub : A ⊆ {Finset.univ} := by
        intro S hS
        have hSc : 3 ≤ S.card := hA3 S hS
        have hSle : S.card ≤ 4 := by simpa using card_le_univ S
        by_cases h4 : S.card = 4
        · exact mem_singleton.mpr (eq_univ_of_card S (by simpa using h4))
        · exfalso
          have hSc3 : S.card = 3 := by omega
          have hne : Sᶜ.Nonempty := by
            rw [← card_pos, card_compl, Fintype.card_fin]; omega
          rcases hne with ⟨v, hv⟩
          have hvnot : v ∉ S := mem_compl.mp hv
          have hSv : S = Finset.univ.erase v := by
            apply eq_of_subset_of_card_le
            · intro x hx
              exact mem_erase.mpr ⟨fun hxv => hvnot (hxv ▸ hx), mem_univ x⟩
            · rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, hSc3]
          exact h3A v (hSv ▸ hS)
      have hA1 : A.card ≤ 1 := (card_le_card hAsub).trans (by simp)
      have hB7 : B.card ≤ 7 := (card_le_card hBV).trans hV_card
      omega
  by_cases hR5 : 5 ≤ R.card
  · exact hasym L R hLV hRV hinter hR5
  · by_cases hL5 : 5 ≤ L.card
    · have := hasym R L hRV hLV (fun T hT S hS => by rw [inter_comm]; exact hinter S hS T hT) hL5
      omega
    · omega

/-! ### Part 2: Elementary Euclid prime `p > n` with `p % 3 = 2` and interval counting -/

private lemma prod_mod_three_eq_one (l : List ℕ) (hl : ∀ q ∈ l, q % 3 = 1) :
    l.prod % 3 = 1 := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    rw [List.prod_cons, Nat.mul_mod]
    have hq := hl q (by simp)
    have hqs := ih (fun r hr => hl r (by simp [hr]))
    rw [hq, hqs]

/-- For every `M : ℕ`, there exists a prime `p > M` with `p % 3 = 2`. -/
private lemma exists_prime_gt_mod_three (M : ℕ) :
    ∃ p : ℕ, p.Prime ∧ M < p ∧ p % 3 = 2 := by
  let k := max M 2
  let N := 3 * k.factorial - 1
  have hk2 : 2 ≤ k := le_max_right M 2
  have hfac : 2 ≤ k.factorial := by
    calc 2 = Nat.factorial 2 := rfl
      _ ≤ k.factorial := Nat.factorial_le hk2
  have hN_ge : 5 ≤ N := by dsimp only [N]; omega
  have hN_ne : N ≠ 0 := by omega
  have hN_mod : N % 3 = 2 := by dsimp only [N]; omega
  have hnot_all : ¬ (∀ q ∈ N.primeFactorsList, q % 3 = 1) := by
    intro hall
    have hprod := prod_mod_three_eq_one N.primeFactorsList hall
    rw [Nat.prod_primeFactorsList hN_ne] at hprod
    omega
  push Not at hnot_all
  rcases hnot_all with ⟨p, hp_mem, hp_ne1⟩
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
  have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactorsList hp_mem
  have hp_gt : M < p := by
    by_contra hle
    have hpk : p ≤ k := le_trans (not_lt.mp hle) (le_max_left M 2)
    have hpfac : p ∣ k.factorial := hp_prime.dvd_factorial.mpr hpk
    have hp3 : p ∣ 3 * k.factorial := dvd_mul_of_dvd_right hpfac 3
    have hN1 : N + 1 = 3 * k.factorial := by dsimp only [N]; omega
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hp_dvd).mp (hN1.symm ▸ hp3)
    exact hp_prime.not_dvd_one hp1
  have hp_ne0 : p % 3 ≠ 0 := by
    intro h0
    have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have h3N : 3 ∣ N := dvd_trans h3p hp_dvd
    omega
  exact ⟨p, hp_prime, hp_gt, by omega⟩

/-- Every block of `v` consecutive integers in `Icc L R` hits a fixed residue class mod `v`,
so `v * #{r ∈ Icc L R | (v : ℤ) ∣ w * r - c} + v ≥ (Icc L R).card` when `Nat.Coprime v w`. -/
private lemma card_filter_congr_ge (L R v w : ℕ) (c : ℤ) (hv : 1 ≤ v) (hcop : Nat.Coprime v w) :
    (Icc L R).card ≤ v * ((Icc L R).filter (fun r : ℕ => (v : ℤ) ∣ (w : ℤ) * (r : ℤ) - c)).card + v := by
  by_cases hLR : R < L
  · simp [Icc_eq_empty_of_lt hLR]
  push Not at hLR
  let q := (R + 1 - L) / v
  have hcard_Icc : (Icc L R).card = R + 1 - L := by rw [Nat.card_Icc]
  have hq_bound : R + 1 - L ≤ v * q + v := by
    dsimp only [q]
    have := Nat.div_add_mod (R + 1 - L) v
    have := Nat.mod_lt (R + 1 - L) (by omega : 0 < v)
    omega
  have hblocks : ∀ k ∈ range q, ∃ r ∈ Icc (L + k * v) (L + k * v + v - 1),
      (v : ℤ) ∣ (w : ℤ) * (r : ℤ) - c := by
    intro k _
    have : NeZero v := ⟨by omega⟩
    let wz : ZMod v := (w : ZMod v)
    have hwu : IsUnit wz := (ZMod.isUnit_iff_coprime w v).mpr hcop.symm
    rcases hwu with ⟨u, hu⟩
    let target : ZMod v := ((c : ZMod v) - (w : ZMod v) * ((L + k * v : ℕ) : ZMod v)) * (u⁻¹ : (ZMod v)ˣ)
    let r0 := target.val
    have hr0_lt : r0 < v := ZMod.val_lt target
    refine ⟨L + k * v + r0, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val target]
    dsimp only [target]
    push_cast
    have hmul : (w : ZMod v) * ((u⁻¹ : (ZMod v)ˣ) : ZMod v) = 1 := by
      change wz * ((u⁻¹ : (ZMod v)ˣ) : ZMod v) = 1
      rw [← hu]
      exact_mod_cast u.mul_inv
    calc (w : ZMod v) * ((L : ZMod v) + (k : ZMod v) * (v : ZMod v) +
          ((c : ZMod v) - (w : ZMod v) * ((L : ZMod v) + (k : ZMod v) * (v : ZMod v))) *
            ((u⁻¹ : (ZMod v)ˣ) : ZMod v)) - (c : ZMod v)
        = (w : ZMod v) * ((L : ZMod v) + (k : ZMod v) * (v : ZMod v)) +
          ((c : ZMod v) - (w : ZMod v) * ((L : ZMod v) + (k : ZMod v) * (v : ZMod v))) *
            ((w : ZMod v) * ((u⁻¹ : (ZMod v)ˣ) : ZMod v)) - (c : ZMod v) := by ring
      _ = 0 := by rw [hmul]; ring
  have hq_le : q ≤ ((Icc L R).filter (fun r : ℕ => (v : ℤ) ∣ (w : ℤ) * (r : ℤ) - c)).card := by
    choose f hf_mem hf_dvd using hblocks
    have hinj : Set.InjOn (fun k => if hk : k ∈ range q then f k hk else 0) (range q) := by
      intro k1 hk1 k2 hk2 heq
      have h1 : k1 ∈ range q := mem_coe.mp hk1
      have h2 : k2 ∈ range q := mem_coe.mp hk2
      simp only [h1, h2, ↓reduceDIte] at heq
      have hr1 := mem_Icc.mp (hf_mem k1 h1)
      have hr2 := mem_Icc.mp (hf_mem k2 h2)
      rw [heq] at hr1
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul1 : (k1 + 1) * v ≤ k2 * v := Nat.mul_le_mul_right v hlt
        have hstep : k1 * v + v = (k1 + 1) * v := by ring
        omega
      · have hmul2 : (k2 + 1) * v ≤ k1 * v := Nat.mul_le_mul_right v hgt
        have hstep : k2 * v + v = (k2 + 1) * v := by ring
        omega
    have hmaps : Set.MapsTo (fun k => if hk : k ∈ range q then f k hk else 0)
        (range q) ((Icc L R).filter (fun r : ℕ => (v : ℤ) ∣ (w : ℤ) * (r : ℤ) - c)) := by
      intro k hk
      have hk' : k ∈ range q := mem_coe.mp hk
      simp only [hk', ↓reduceDIte]
      have hr := mem_Icc.mp (hf_mem k hk')
      have hkq : k + 1 ≤ q := mem_range.mp hk'
      have hqv : q * v ≤ R + 1 - L := Nat.div_mul_le_self (R + 1 - L) v
      have hkv : (k + 1) * v ≤ q * v := Nat.mul_le_mul_right v hkq
      have hstep : k * v + v = (k + 1) * v := by ring
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hf_dvd k hk'⟩)
    have hc := Finset.card_le_card_of_injOn _ hmaps hinj
    rwa [card_range] at hc
  have hmul : v * q ≤ v * ((Icc L R).filter (fun r : ℕ => (v : ℤ) ∣ (w : ℤ) * (r : ℤ) - c)).card :=
    Nat.mul_le_mul_left v hq_le
  omega

private def condJ (pr v w : ℕ) (t : ℤ) : Finset ℕ :=
  let m := pr / 3
  (Icc (m + 1) (2 * m + 1)).filter (fun r =>
    t * (pr : ℤ) + (v : ℤ) * (m + 1) ≤ (w : ℤ) * r ∧
    (w : ℤ) * r ≤ t * (pr : ℤ) + (v : ℤ) * (2 * m + 1))

private def condG (pr v w : ℕ) (t : ℤ) : Finset ℕ :=
  (condJ pr v w t).filter (fun r => (v : ℤ) ∣ (w : ℤ) * r - t * (pr : ℤ))

private lemma cond_sum_free_sumG_le (n pr v w : ℕ) (hpr_prime : pr.Prime)
    (hpr_mod : pr % 3 = 2) (hpr_big : 1200 * n ^ 2 + 1200 < pr)
    (hv1 : 1 ≤ v) (hvw : v < w) (hwn : w ≤ n) :
    let m := pr / 3
    let A_set := Icc 1 (pr - 1)
    let inS (a y : ℕ) : Prop := m + 1 ≤ (a * y) % pr ∧ (a * y) % pr ≤ 2 * m + 1
    ∑ t ∈ Icc (-(n : ℤ)) (n : ℤ), (condG pr v w t).card ≤
      (A_set.filter (fun a => inS a v ∧ inS a w)).card := by
  intro m A_set inS
  have hpr_eq : pr = 3 * m + 2 := by dsimp only [m]; omega
  have : Fact pr.Prime := ⟨hpr_prime⟩
  have hv_lt_pr : v < pr := by nlinarith
  have hw_lt_pr : w < pr := by nlinarith
  have hv0 : (v : ZMod pr) ≠ 0 := by
    intro h0
    exact Nat.not_dvd_of_pos_of_lt hv1 hv_lt_pr ((ZMod.natCast_eq_zero_iff v pr).mp h0)
  have hcop_vpr : Nat.Coprime v pr :=
    (hpr_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hv1 hv_lt_pr)).symm
  let T_range : Finset ℤ := Icc (-(n : ℤ)) (n : ℤ)
  have hG_disj : Set.PairwiseDisjoint (T_range : Set ℤ) (condG pr v w) := by
    intro t1 _ t2 _ hne_t
    change Disjoint (condG pr v w t1) (condG pr v w t2)
    rw [disjoint_left]; intro r hr1 hr2
    have h1 := mem_filter.mp hr1
    have h2 := mem_filter.mp hr2
    have hJ1 := (mem_filter.mp h1.1).2
    have hJ2 := (mem_filter.mp h2.1).2
    have hdvd_diff : (v : ℤ) ∣ (t2 - t1) * (pr : ℤ) := by
      have hsub := dvd_sub h1.2 h2.2
      have heq : ((w : ℤ) * r - t1 * (pr : ℤ)) - ((w : ℤ) * r - t2 * (pr : ℤ)) =
          (t2 - t1) * (pr : ℤ) := by ring
      rwa [heq] at hsub
    have hcop_z : IsCoprime (v : ℤ) (pr : ℤ) := by exact_mod_cast hcop_vpr.isCoprime
    have hv_dvd_t : (v : ℤ) ∣ (t2 - t1) := hcop_z.dvd_of_dvd_mul_right hdvd_diff
    rcases hv_dvd_t with ⟨k, hk⟩
    have hk0 : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hk; exact hne_t (by omega)
    have hdiff_bound : |(t2 - t1) * (pr : ℤ)| ≤ (v : ℤ) * (m : ℤ) := by
      rw [abs_le]; constructor <;> nlinarith
    have hdiff_ge : (v : ℤ) * (pr : ℤ) ≤ |(t2 - t1) * (pr : ℤ)| := by
      rw [hk, mul_assoc, abs_mul, abs_of_pos (by omega : (0 : ℤ) < v), abs_mul,
          abs_of_pos (by omega : (0 : ℤ) < pr)]
      have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
      have h1 : (pr : ℤ) ≤ |k| * (pr : ℤ) := by nlinarith
      exact mul_le_mul_of_nonneg_left h1 (by omega : (0 : ℤ) ≤ v)
    nlinarith
  let phi (r : ℕ) : ℕ := ((r : ZMod pr) * (v : ZMod pr)⁻¹).val
  have hphi_inj : Set.InjOn phi (T_range.biUnion (condG pr v w)) := by
    intro r1 hr1 r2 hr2 heq
    rcases mem_biUnion.mp (mem_coe.mp hr1) with ⟨t1, _, h1⟩
    rcases mem_biUnion.mp (mem_coe.mp hr2) with ⟨t2, _, h2⟩
    have hr1r := mem_Icc.mp (mem_filter.mp (mem_filter.mp h1).1).1
    have hr2r := mem_Icc.mp (mem_filter.mp (mem_filter.mp h2).1).1
    have hz : ((phi r1 : ZMod pr) * (v : ZMod pr)) = ((phi r2 : ZMod pr) * (v : ZMod pr)) := by
      rw [heq]
    dsimp only [phi] at hz
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_assoc, mul_assoc,
        inv_mul_cancel₀ hv0, mul_one, mul_one] at hz
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega : r1 < pr), Nat.mod_eq_of_lt (by omega : r2 < pr)] at hv
    exact hv
  have hphi_maps : Set.MapsTo phi (T_range.biUnion (condG pr v w))
      (A_set.filter (fun a => inS a v ∧ inS a w)) := by
    intro r hr
    rcases mem_biUnion.mp (mem_coe.mp hr) with ⟨t, _, hGt⟩
    have hJ := (mem_filter.mp (mem_filter.mp hGt).1).2
    have hrr := mem_Icc.mp (mem_filter.mp (mem_filter.mp hGt).1).1
    have hdvd := (mem_filter.mp hGt).2
    have hr0 : (r : ZMod pr) ≠ 0 := by
      intro h0
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff r pr).mp h0)
    have ha_ne0 : (r : ZMod pr) * (v : ZMod pr)⁻¹ ≠ 0 := mul_ne_zero hr0 (inv_ne_zero hv0)
    have ha_pos : 1 ≤ phi r := by
      have : phi r ≠ 0 := fun h0 => ha_ne0 ((ZMod.val_eq_zero _).mp h0)
      omega
    have ha_le : phi r ≤ pr - 1 := by
      dsimp only [phi]
      have := ZMod.val_lt ((r : ZMod pr) * (v : ZMod pr)⁻¹); omega
    have hav : (phi r * v) % pr = r := by
      have hz : ((phi r * v : ℕ) : ZMod pr) = (r : ZMod pr) := by
        push_cast; dsimp only [phi]
        rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hv0, mul_one]
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : r < pr)] at hval
      exact hval
    rcases hdvd with ⟨s, hs⟩
    have hs_range : (m + 1 : ℤ) ≤ s ∧ s ≤ (2 * m + 1 : ℤ) := by
      constructor <;> nlinarith
    let sn : ℕ := s.toNat
    have hsn_eq : (sn : ℤ) = s := Int.toNat_of_nonneg (by omega)
    have haw : (phi r * w) % pr = sn := by
      have hz_eq2 : (v : ZMod pr) * (sn : ZMod pr) = (w : ZMod pr) * (r : ZMod pr) := by
        have hz0 := congrArg (Int.cast (R := ZMod pr)) hs
        rw [← hsn_eq] at hz0
        push_cast at hz0
        rw [ZMod.natCast_self, mul_zero, sub_zero] at hz0
        exact hz0.symm
      have hz : ((phi r * w : ℕ) : ZMod pr) = (sn : ZMod pr) := by
        push_cast; dsimp only [phi]
        rw [ZMod.natCast_zmod_val]
        apply mul_left_cancel₀ hv0
        calc (v : ZMod pr) * ((r : ZMod pr) * (v : ZMod pr)⁻¹ * (w : ZMod pr))
            = ((v : ZMod pr) * (v : ZMod pr)⁻¹) * ((w : ZMod pr) * (r : ZMod pr)) := by ring
          _ = (w : ZMod pr) * (r : ZMod pr) := by rw [mul_inv_cancel₀ hv0, one_mul]
          _ = (v : ZMod pr) * (sn : ZMod pr) := hz_eq2.symm
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : sn < pr)] at hval
      exact hval
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha_pos, ha_le⟩,
      ⟨⟨hav.symm ▸ hrr.1, hav.symm ▸ hrr.2⟩, ⟨haw.symm ▸ (by omega), haw.symm ▸ (by omega)⟩⟩⟩)
  rw [← card_biUnion hG_disj]
  exact Finset.card_le_card_of_injOn phi hphi_maps hphi_inj

private lemma cond_sum_free_J_le_G (pr v w : ℕ) (t : ℤ) (hv1 : 1 ≤ v) (hcop : Nat.Coprime v w) :
    (condJ pr v w t).card ≤ v * (condG pr v w t).card + v := by
  by_cases hneJ : (condJ pr v w t).Nonempty
  · let L := (condJ pr v w t).min' hneJ
    let R := (condJ pr v w t).max' hneJ
    have hJ_eq : condJ pr v w t = Icc L R := by
      ext r; simp only [mem_Icc]
      constructor
      · intro hr; exact ⟨min'_le _ r hr, le_max' _ r hr⟩
      · rintro ⟨hLr, hrR⟩
        have hL := mem_filter.mp (min'_mem (condJ pr v w t) hneJ)
        have hR := mem_filter.mp (max'_mem (condJ pr v w t) hneJ)
        have hLr_in := mem_Icc.mp hL.1
        have hRr_in := mem_Icc.mp hR.1
        have hw0 : (0 : ℤ) ≤ w := by omega
        have h1 : (w : ℤ) * L ≤ (w : ℤ) * r := mul_le_mul_of_nonneg_left (by exact_mod_cast hLr) hw0
        have h2 : (w : ℤ) * r ≤ (w : ℤ) * R := mul_le_mul_of_nonneg_left (by exact_mod_cast hrR) hw0
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by linarith [hL.2.1], by linarith [hR.2.2]⟩
    unfold condG
    rw [hJ_eq]
    exact card_filter_congr_ge L R v w (t * (pr : ℤ)) hv1 hcop
  · rw [not_nonempty_iff_eq_empty.mp hneJ]; simp

private lemma cond_sum_free_J_sub_Icc (pr v w : ℕ) (t : ℤ) (a0 b0 : ℕ)
    (ha0 : pr / 3 + 1 ≤ a0) (hb0 : b0 ≤ 2 * (pr / 3) + 1)
    (hlo : t * (pr : ℤ) + (v : ℤ) * ((pr / 3 : ℕ) + 1) ≤ (w : ℤ) * a0)
    (hhi : (w : ℤ) * b0 ≤ t * (pr : ℤ) + (v : ℤ) * (2 * (pr / 3 : ℕ) + 1)) :
    b0 + 1 - a0 ≤ (condJ pr v w t).card := by
  have hsub : Icc a0 b0 ⊆ condJ pr v w t := by
    intro r hr
    have hrr := mem_Icc.mp hr
    have hw0 : (0 : ℤ) ≤ w := by omega
    have h1 : (w : ℤ) * a0 ≤ (w : ℤ) * r := mul_le_mul_of_nonneg_left (by exact_mod_cast hrr.1) hw0
    have h2 : (w : ℤ) * r ≤ (w : ℤ) * b0 := mul_le_mul_of_nonneg_left (by exact_mod_cast hrr.2) hw0
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by linarith, by linarith⟩
  have hc := card_le_card hsub
  rwa [Nat.card_Icc] at hc

private lemma cond_sum_free_caseA (n pr v w : ℕ) (hpr_prime : pr.Prime)
    (hpr_mod : pr % 3 = 2) (hpr_big : 1200 * n ^ 2 + 1200 < pr)
    (hv3 : 3 ≤ v) (hvw : v < w) (hwn : w ≤ n) (hcop : Nat.Coprime v w) :
    19 * (pr / 3 + 1) ≤ 100 * ∑ t ∈ Icc (-(n : ℤ)) (n : ℤ), (condG pr v w t).card := by
  let m := pr / 3
  have hpr_eq : pr = 3 * m + 2 := by dsimp only [m]; omega
  have hm_big : 400 * n ^ 2 + 399 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have : Fact pr.Prime := ⟨hpr_prime⟩
  have hw_lt_pr : w < pr := by nlinarith
  let R_int := Icc (m + 1) (2 * m + 1)
  let T_range : Finset ℤ := Icc (-(n : ℤ)) (n : ℤ)
  let q := v / 3
  have hq1 : 1 ≤ q := by dsimp only [q]; omega
  have h5q : v ≤ 5 * q := by dsimp only [q]; omega
  have h3qv : 3 * q ≤ v := by dsimp only [q]; omega
  have hswap : ∑ t ∈ T_range, (condJ pr v w t).card =
      ∑ r ∈ R_int, (T_range.filter (fun t =>
        t * (pr : ℤ) + (v : ℤ) * (m + 1) ≤ (w : ℤ) * (r : ℤ) ∧
        (w : ℤ) * (r : ℤ) ≤ t * (pr : ℤ) + (v : ℤ) * (2 * m + 1))).card := by
    simp only [condJ, Finset.card_filter]
    rw [Finset.sum_comm]
  let goodR : Finset ℕ := R_int.filter (fun r : ℕ =>
    let rem : ℤ := ((w : ℤ) * (r : ℤ) - (v : ℤ) * (2 * m + 1)) % (pr : ℤ)
    rem = 0 ∨ (2 * q : ℤ) < rem)
  have hgood_cnt : ∀ r ∈ goodR,
      q ≤ (T_range.filter (fun t =>
        t * (pr : ℤ) + (v : ℤ) * (m + 1) ≤ (w : ℤ) * (r : ℤ) ∧
        (w : ℤ) * (r : ℤ) ≤ t * (pr : ℤ) + (v : ℤ) * (2 * m + 1))).card := by
    intro r hr
    have hrr := mem_Icc.mp (mem_filter.mp hr).1
    have hrem_ok := (mem_filter.mp hr).2
    dsimp only at hrem_ok
    let A : ℤ := (w : ℤ) * (r : ℤ) - (v : ℤ) * (2 * m + 1)
    let t0 : ℤ := A / (pr : ℤ)
    let rem : ℤ := A % (pr : ℤ)
    have hdiv : (pr : ℤ) * t0 + rem = A := Int.mul_ediv_add_emod A (pr : ℤ)
    have hrem0 : 0 ≤ rem := Int.emod_nonneg A (by omega)
    have hrem_lt : rem < (pr : ℤ) := Int.emod_lt_of_pos A (by omega)
    have hpr_pos : (0 : ℤ) < (pr : ℤ) := by omega
    have hA_lo : -(n : ℤ) * (pr : ℤ) < A := by
      dsimp only [A]
      have h1 : (v : ℤ) ≤ (n : ℤ) := by exact_mod_cast (le_trans hvw.le hwn)
      have h2 : (0 : ℤ) ≤ (w : ℤ) * (r : ℤ) := by positivity
      have h3 : (2 * (m : ℤ) + 1) < (pr : ℤ) := by omega
      have h4 : (0 : ℤ) < (v : ℤ) := by omega
      have h5 : (0 : ℤ) ≤ (pr : ℤ) := by omega
      nlinarith only [h1, h2, h3, h4, h5]
    have hA_hi : A + (q : ℤ) * (pr : ℤ) < (n : ℤ) * (pr : ℤ) := by
      dsimp only [A]
      have h1 : (w : ℤ) ≤ (n : ℤ) := by exact_mod_cast hwn
      have h2 : (r : ℤ) ≤ 2 * (m : ℤ) + 1 := by exact_mod_cast hrr.2
      have h3 : 3 * (q : ℤ) ≤ (v : ℤ) := by exact_mod_cast h3qv
      have h4 : (v : ℤ) ≤ (n : ℤ) := by exact_mod_cast (le_trans hvw.le hwn)
      have h5 : (pr : ℤ) = 3 * (m : ℤ) + 2 := by omega
      have h6 : (0 : ℤ) ≤ (n : ℤ) := by omega
      have h7 : (0 : ℤ) ≤ (m : ℤ) := by omega
      have h8 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq1
      nlinarith only [h1, h2, h3, h4, h5, h6, h7, h8]
    have hA_def : A = (w : ℤ) * (r : ℤ) - (v : ℤ) * (2 * (m : ℤ) + 1) := rfl
    have h3qv_z : 3 * (q : ℤ) ≤ (v : ℤ) := by exact_mod_cast h3qv
    have hpr_z : (pr : ℤ) = 3 * (m : ℤ) + 2 := by omega
    have hm_z : (0 : ℤ) ≤ (m : ℤ) := by omega
    have hq_z : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq1
    have h2q_lt_pr : 2 * (q : ℤ) < (pr : ℤ) := by
      have : (q : ℤ) ≤ (n : ℤ) := by omega
      have : 400 * (n : ℤ) ^ 2 + 399 ≤ (m : ℤ) := by exact_mod_cast hm_big
      nlinarith only [this, hpr_z, hq_z, ‹(q : ℤ) ≤ (n : ℤ)›]
    rcases hrem_ok with hremz | hremgt
    · have hsub : Icc t0 (t0 + (q : ℤ) - 1) ⊆ T_range.filter (fun t =>
          t * (pr : ℤ) + (v : ℤ) * (m + 1) ≤ (w : ℤ) * (r : ℤ) ∧
          (w : ℤ) * (r : ℤ) ≤ t * (pr : ℤ) + (v : ℤ) * (2 * m + 1)) := by
        intro t ht
        have htr := mem_Icc.mp ht
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
        · have : -(n : ℤ) * (pr : ℤ) < (pr : ℤ) * t0 := by linarith only [hA_lo, hdiv, hremz]
          nlinarith only [this, htr.1, hpr_pos]
        · have : (pr : ℤ) * (t0 + (q : ℤ)) < (n : ℤ) * (pr : ℤ) := by linarith only [hA_hi, hdiv, hremz]
          nlinarith only [this, htr.2, hpr_pos]
        · have hdt : (t - t0) * (pr : ℤ) ≤ ((q : ℤ) - 1) * (pr : ℤ) := by
            nlinarith only [htr.2, hpr_pos]
          nlinarith only [hdiv, hremz, hA_def, hdt, h3qv_z, hpr_z, hm_z, hq_z, h2q_lt_pr]
        · nlinarith only [hdiv, hremz, hA_def, htr.1, hpr_pos]
      have hc := card_le_card hsub
      rw [Int.card_Icc] at hc
      omega
    · have hsub : Icc (t0 + 1) (t0 + (q : ℤ)) ⊆ T_range.filter (fun t =>
          t * (pr : ℤ) + (v : ℤ) * (m + 1) ≤ (w : ℤ) * (r : ℤ) ∧
          (w : ℤ) * (r : ℤ) ≤ t * (pr : ℤ) + (v : ℤ) * (2 * m + 1)) := by
        intro t ht
        have htr := mem_Icc.mp ht
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
        · have : -(n : ℤ) * (pr : ℤ) < (pr : ℤ) * (t0 + 1) := by linarith only [hA_lo, hdiv, hrem_lt]
          nlinarith only [this, htr.1, hpr_pos]
        · have : (pr : ℤ) * (t0 + (q : ℤ)) < (n : ℤ) * (pr : ℤ) := by linarith only [hA_hi, hdiv, hrem0]
          nlinarith only [this, htr.2, hpr_pos]
        · have hdt : (t - t0) * (pr : ℤ) ≤ (q : ℤ) * (pr : ℤ) := by
            nlinarith only [htr.2, hpr_pos]
          nlinarith only [hdiv, hremgt, hA_def, hdt, h3qv_z, hpr_z, hm_z]
        · have : A < (pr : ℤ) * (t0 + 1) := by linarith only [hdiv, hrem_lt]
          nlinarith only [this, hA_def, htr.1, hpr_pos]
      have hc := card_le_card hsub
      rw [Int.card_Icc] at hc
      omega
  have hbad_card : (R_int \ goodR).card ≤ 2 * q := by
    let badR := R_int \ goodR
    let f_rem (r : ℕ) : ℤ := ((w : ℤ) * r - (v : ℤ) * (2 * m + 1)) % (pr : ℤ)
    have hmaps : Set.MapsTo f_rem badR (Icc (1 : ℤ) (2 * q)) := by
      intro r hr
      have hr' := mem_sdiff.mp (mem_coe.mp hr)
      have hnot : ¬ (f_rem r = 0 ∨ (2 * q : ℤ) < f_rem r) := fun h =>
        hr'.2 (mem_filter.mpr ⟨hr'.1, h⟩)
      have h0 : 0 ≤ f_rem r := Int.emod_nonneg _ (by omega)
      exact mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hinj : Set.InjOn f_rem badR := by
      intro r1 hr1 r2 hr2 heq
      have hr1r := mem_Icc.mp (mem_sdiff.mp (mem_coe.mp hr1)).1
      have hr2r := mem_Icc.mp (mem_sdiff.mp (mem_coe.mp hr2)).1
      have hw0 : (w : ZMod pr) ≠ 0 := by
        intro h0
        exact Nat.not_dvd_of_pos_of_lt (by omega) hw_lt_pr ((ZMod.natCast_eq_zero_iff w pr).mp h0)
      have hz : (((w : ℤ) * r1 - (v : ℤ) * (2 * m + 1) : ℤ) : ZMod pr) =
          (((w : ℤ) * r2 - (v : ℤ) * (2 * m + 1) : ℤ) : ZMod pr) := by
        rw [← ZMod.intCast_mod ((w : ℤ) * r1 - (v : ℤ) * (2 * m + 1)),
            ← ZMod.intCast_mod ((w : ℤ) * r2 - (v : ℤ) * (2 * m + 1))]
        exact congrArg Int.cast heq
      push_cast at hz
      have hz2 : (w : ZMod pr) * (r1 : ZMod pr) = (w : ZMod pr) * (r2 : ZMod pr) := by
        linear_combination hz
      have hreq : (r1 : ZMod pr) = (r2 : ZMod pr) := mul_left_cancel₀ hw0 hz2
      have hv := congrArg ZMod.val hreq
      rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega : r1 < pr), Nat.mod_eq_of_lt (by omega : r2 < pr)] at hv
      exact hv
    have hc := Finset.card_le_card_of_injOn f_rem hmaps hinj
    rw [Int.card_Icc] at hc
    dsimp only [badR] at hc
    omega
  have hgood_card : (m + 1) - 2 * q ≤ goodR.card := by
    have h1 : goodR.card + (R_int \ goodR).card = R_int.card := by
      rw [add_comm, card_sdiff_add_card_eq_card (filter_subset _ _)]
    have hRcard : R_int.card = m + 1 := by dsimp only [R_int]; rw [Nat.card_Icc]; omega
    omega
  have hsumJ_ge : q * (m + 1 - 2 * q) ≤ ∑ t ∈ T_range, (condJ pr v w t).card := by
    rw [hswap]
    calc q * (m + 1 - 2 * q)
        ≤ q * goodR.card := Nat.mul_le_mul_left q hgood_card
      _ = ∑ _r ∈ goodR, q := by simp [mul_comm]
      _ ≤ ∑ r ∈ goodR, (T_range.filter (fun t =>
            t * (pr : ℤ) + (v : ℤ) * (m + 1) ≤ (w : ℤ) * r ∧
            (w : ℤ) * r ≤ t * (pr : ℤ) + (v : ℤ) * (2 * m + 1))).card :=
          Finset.sum_le_sum hgood_cnt
      _ ≤ ∑ r ∈ R_int, _ := Finset.sum_le_sum_of_subset (filter_subset _ _)
  have hsumJ_le : ∑ t ∈ T_range, (condJ pr v w t).card ≤
      v * (∑ t ∈ T_range, (condG pr v w t).card) + v * (2 * n + 1) := by
    calc ∑ t ∈ T_range, (condJ pr v w t).card
        ≤ ∑ t ∈ T_range, (v * (condG pr v w t).card + v) :=
          Finset.sum_le_sum (fun t _ => cond_sum_free_J_le_G pr v w t (by omega) hcop)
      _ = v * (∑ t ∈ T_range, (condG pr v w t).card) + T_range.card * v := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
      _ = v * (∑ t ∈ T_range, (condG pr v w t).card) + v * (2 * n + 1) := by
          have hTc : T_range.card = 2 * n + 1 := by dsimp only [T_range]; rw [Int.card_Icc]; omega
          rw [hTc, mul_comm (2 * n + 1) v]
  have hfinal_mul : v * (19 * (m + 1)) ≤ v * (100 * (∑ t ∈ T_range, (condG pr v w t).card)) := by
    have hqle : q ≤ n := by omega
    have hvle : v ≤ n := by omega
    have hq_sub : q * (m + 1) ≤ q * (m + 1 - 2 * q) + 2 * q * q := by
      have : 2 * q ≤ m + 1 := by nlinarith
      zify [this]; ring_nf; linarith
    nlinarith
  exact Nat.le_of_mul_le_mul_left hfinal_mul (by omega)

private lemma cond_sum_free_caseB (n pr w : ℕ)
    (hpr_mod : pr % 3 = 2) (hpr_big : 1200 * n ^ 2 + 1200 < pr)
    (hw3 : 3 ≤ w) (hwn : w ≤ n) :
    19 * (pr / 3 + 1) ≤ 100 * ∑ t ∈ Icc (-(n : ℤ)) (n : ℤ), (condG pr 1 w t).card := by
  let m := pr / 3
  have hpr_eq : pr = 3 * m + 2 := by dsimp only [m]; omega
  have hm_big : 400 * n ^ 2 + 399 ≤ m := by omega
  let T_range : Finset ℤ := Icc (-(n : ℤ)) (n : ℤ)
  let t_lo : ℕ := (w + 1) / 3
  let t_hi : ℕ := (2 * w - 2) / 3
  have ht_le : t_lo ≤ t_hi := by dsimp only [t_lo, t_hi]; omega
  have h5cnt : w ≤ 5 * (t_hi + 1 - t_lo) := by dsimp only [t_lo, t_hi]; omega
  have hGt_ge : ∀ t ∈ Icc t_lo t_hi, m - 4 * w ≤ w * (condG pr 1 w (t : ℤ)).card := by
    intro t ht
    have htr := mem_Icc.mp ht
    have h3t_lo : w ≤ 3 * t + 1 := by dsimp only [t_lo] at htr; omega
    have h3t_hi : 3 * t + 2 ≤ 2 * w := by dsimp only [t_hi] at htr; omega
    have hGeq : condG pr 1 w (t : ℤ) = condJ pr 1 w (t : ℤ) := by
      ext r; simp [condG]
    rw [hGeq]
    set q1 : ℕ := (t * pr + (m + 1) + w - 1) / w with hq1_def
    set q2 : ℕ := (t * pr + (2 * m + 1)) / w with hq2_def
    let a0 : ℕ := q1 + 1
    let b0 : ℕ := q2 - 1
    have ha0_ge : m + 1 ≤ a0 := by
      have hwm0 : m * w ≤ t * pr + m + w := by nlinarith only [h3t_lo, hpr_eq]
      have hwm : m * w ≤ t * pr + (m + 1) + w - 1 := by omega
      have hq1 : m ≤ q1 := (Nat.le_div_iff_mul_le (by omega : 0 < w)).mpr hwm
      omega
    have hb0_le : b0 ≤ 2 * m + 1 := by
      have hwm : t * pr + (2 * m + 1) < (2 * m + 3) * w := by nlinarith only [h3t_hi, hpr_eq, hw3]
      have hq2 : q2 < 2 * m + 3 := (Nat.div_lt_iff_lt_mul (by omega : 0 < w)).mpr hwm
      omega
    have hlo : (t : ℤ) * (pr : ℤ) + (1 : ℤ) * ((m : ℕ) + 1) ≤ (w : ℤ) * a0 := by
      have h1 : t * pr + (m + 1) + w - 1 < w * (q1 + 1) := by
        have hdm := Nat.div_add_mod (t * pr + (m + 1) + w - 1) w
        have hml := Nat.mod_lt (t * pr + (m + 1) + w - 1) (by omega : 0 < w)
        rw [← hq1_def] at hdm
        nlinarith only [hdm, hml]
      dsimp only [a0]; omega
    have hhi : (w : ℤ) * b0 ≤ (t : ℤ) * (pr : ℤ) + (1 : ℤ) * (2 * (m : ℕ) + 1) := by
      have h1 : w * q2 ≤ t * pr + (2 * m + 1) := Nat.mul_div_le _ _
      have h2 : b0 ≤ q2 := Nat.sub_le _ 1
      have h3 : w * b0 ≤ w * q2 := Nat.mul_le_mul_left w h2
      omega
    have hcard := cond_sum_free_J_sub_Icc pr 1 w (t : ℤ) a0 b0 ha0_ge hb0_le hlo hhi
    have hba : m - 4 * w ≤ w * (b0 + 1 - a0) := by
      have h2 : w * q1 ≤ t * pr + (m + 1) + w - 1 := Nat.mul_div_le _ _
      have h3 : t * pr + (2 * m + 1) < w * (q2 + 1) := by
        have hdm := Nat.div_add_mod (t * pr + (2 * m + 1)) w
        have hml := Nat.mod_lt (t * pr + (2 * m + 1)) (by omega : 0 < w)
        rw [← hq2_def] at hdm
        nlinarith only [hdm, hml]
      have h2' : w * q1 ≤ t * pr + m + w := by omega
      have h3' : t * pr + 2 * m + 1 < w * q2 + w := by linarith
      have h4 : 1 ≤ q2 := (Nat.le_div_iff_mul_le (by omega : 0 < w)).mpr (by nlinarith only [hm_big, hwn, hw3])
      have h2w_lt_m : 4 * w < m := by nlinarith only [hm_big, hwn, hw3]
      have hq1_lt_q2 : q1 + 1 ≤ q2 := by
        have hlt : w * (q1 + 1) < w * (q2 + 1) := by
          have : w * (q1 + 1) = w * q1 + w := by ring
          have : w * (q2 + 1) = w * q2 + w := by ring
          omega
        exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt)
      have hsub : b0 + 1 - a0 = q2 - (q1 + 1) := by dsimp only [a0, b0]; omega
      rw [hsub]
      have hmul_sub : w * (q2 - (q1 + 1)) + w * q1 + w = w * q2 := by
        have h1 : w * (q2 - (q1 + 1)) + w * (q1 + 1) = w * q2 := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hq1_lt_q2]
        have h2e : w * (q1 + 1) = w * q1 + w := by ring
        omega
      omega
    have hw_card : w * (b0 + 1 - a0) ≤ w * (condJ pr 1 w (t : ℤ)).card := Nat.mul_le_mul_left w hcard
    omega
  let Tsub : Finset ℤ := (Icc t_lo t_hi).image (fun t : ℕ => (t : ℤ))
  have hTsub_sub : Tsub ⊆ T_range := by
    intro x hx; rcases mem_image.mp hx with ⟨t, ht, rfl⟩
    have htr := mem_Icc.mp ht
    dsimp only [T_range, t_hi] at htr ⊢
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum_ge : (t_hi + 1 - t_lo) * (m - 4 * w) ≤ w * ∑ t ∈ T_range, (condG pr 1 w t).card := by
    calc (t_hi + 1 - t_lo) * (m - 4 * w)
        = ∑ _t ∈ Icc t_lo t_hi, (m - 4 * w) := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      _ ≤ ∑ t ∈ Icc t_lo t_hi, w * (condG pr 1 w (t : ℤ)).card := Finset.sum_le_sum hGt_ge
      _ = w * ∑ t ∈ Icc t_lo t_hi, (condG pr 1 w (t : ℤ)).card := (Finset.mul_sum _ _ _).symm
      _ = w * ∑ t ∈ Tsub, (condG pr 1 w t).card := by
          congr 1; rw [Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)]
      _ ≤ w * ∑ t ∈ T_range, (condG pr 1 w t).card :=
          Nat.mul_le_mul_left w (Finset.sum_le_sum_of_subset hTsub_sub)
  have hfinal_mul : w * (19 * (m + 1)) ≤ w * (100 * ∑ t ∈ T_range, (condG pr 1 w t).card) := by
    have hm4 : 4 * w ≤ m := by nlinarith
    have h1 : (t_hi + 1 - t_lo) * m ≤ (t_hi + 1 - t_lo) * (m - 4 * w) + (t_hi + 1 - t_lo) * (4 * w) := by
      zify [hm4]; ring_nf; linarith
    have hcnt_le : t_hi + 1 - t_lo ≤ w := by dsimp only [t_lo, t_hi]; omega
    nlinarith
  exact Nat.le_of_mul_le_mul_left hfinal_mul (by omega)

private lemma cond_sum_free_caseC (n pr w : ℕ)
    (hpr_mod : pr % 3 = 2) (hpr_big : 1200 * n ^ 2 + 1200 < pr)
    (hvw : 2 < w) (hwn : w ≤ n) (hcop : Nat.Coprime 2 w) :
    19 * (pr / 3 + 1) ≤ 100 * ∑ t ∈ Icc (-(n : ℤ)) (n : ℤ), (condG pr 2 w t).card := by
  let m := pr / 3
  have hpr_eq : pr = 3 * m + 2 := by dsimp only [m]; omega
  have hm_big : 400 * n ^ 2 + 399 ≤ m := by omega
  let T_range : Finset ℤ := Icc (-(n : ℤ)) (n : ℤ)
  have hw_odd : w % 2 = 1 := by
    have h2ndvd : ¬ 2 ∣ w := fun hd => by
      have := Nat.dvd_gcd (dvd_refl 2) hd
      rw [hcop.gcd_eq_one] at this; omega
    omega
  by_cases hw3 : w = 3
  · subst hw3
    have hJ0 : m / 3 - 2 ≤ (condJ pr 2 3 0).card := by
      let a0 := m + 1
      let b0 := (4 * m + 2) / 3
      have h1 := cond_sum_free_J_sub_Icc pr 2 3 0 a0 b0 le_rfl (by dsimp only [b0]; omega)
        (by dsimp only [a0]; omega) (by dsimp only [b0]; omega)
      dsimp only [a0, b0] at h1; omega
    have hJ1 : m / 3 - 2 ≤ (condJ pr 2 3 1).card := by
      let a0 := (5 * m + 4) / 3 + 1
      let b0 := 2 * m + 1
      have h1 := cond_sum_free_J_sub_Icc pr 2 3 1 a0 b0 (by dsimp only [a0]; omega) le_rfl
        (by dsimp only [a0]; omega) (by dsimp only [b0]; omega)
      dsimp only [a0, b0] at h1; omega
    have h0in : (0 : ℤ) ∈ T_range := mem_Icc.mpr ⟨by omega, by omega⟩
    have h1in : (1 : ℤ) ∈ T_range := mem_Icc.mpr ⟨by omega, by omega⟩
    have hG0 := cond_sum_free_J_le_G pr 2 3 0 (by omega) hcop
    have hG1 := cond_sum_free_J_le_G pr 2 3 1 (by omega) hcop
    have hsub01 : ({0, 1} : Finset ℤ) ⊆ T_range := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx'
      · exact h0in
      · exact mem_singleton.mp hx' ▸ h1in
    have hsum01 : (condG pr 2 3 0).card + (condG pr 2 3 1).card ≤
        ∑ t ∈ T_range, (condG pr 2 3 t).card := by
      have := Finset.sum_le_sum_of_subset (f := fun t => (condG pr 2 3 t).card) hsub01
      rwa [Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1)] at this
    dsimp only [T_range, m] at hsum01 hJ0 hJ1 ⊢
    omega
  · have hw5 : 5 ≤ w := by omega
    let t_lo : ℕ := w / 3
    let t_hi : ℕ := (2 * w - 4) / 3
    have ht_le : t_lo ≤ t_hi := by dsimp only [t_lo, t_hi]; omega
    have h5cnt : w ≤ 5 * (t_hi + 1 - t_lo) := by
      dsimp only [t_lo, t_hi]
      by_cases h10 : w ≤ 10
      · interval_cases w <;> omega
      · omega
    have hGt_ge : ∀ t ∈ Icc t_lo t_hi, 2 * m - 6 * w ≤ 2 * w * (condG pr 2 w (t : ℤ)).card + 2 * w := by
      intro t ht
      have htr := mem_Icc.mp ht
      have h3t_lo : w ≤ 3 * t + 2 := by dsimp only [t_lo] at htr; omega
      have h3t_hi : 3 * t + 4 ≤ 2 * w := by dsimp only [t_hi] at htr; omega
      have hJG := cond_sum_free_J_le_G pr 2 w (t : ℤ) (by omega) hcop
      set q1 : ℕ := (t * pr + 2 * (m + 1) + w - 1) / w with hq1_def
      set q2 : ℕ := (t * pr + 2 * (2 * m + 1)) / w with hq2_def
      let a0 : ℕ := q1 + 1
      let b0 : ℕ := q2 - 1
      have ha0_ge : m + 1 ≤ a0 := by
        have hwm0 : m * w ≤ t * pr + 2 * m + w + 1 := by nlinarith only [h3t_lo, hpr_eq]
        have hwm : m * w ≤ t * pr + 2 * (m + 1) + w - 1 := by omega
        have hq1 : m ≤ q1 := (Nat.le_div_iff_mul_le (by omega : 0 < w)).mpr hwm
        omega
      have hb0_le : b0 ≤ 2 * m + 1 := by
        have hwm : t * pr + 2 * (2 * m + 1) < (2 * m + 3) * w := by nlinarith only [h3t_hi, hpr_eq, hw5]
        have hq2 : q2 < 2 * m + 3 := (Nat.div_lt_iff_lt_mul (by omega : 0 < w)).mpr hwm
        omega
      have hlo : (t : ℤ) * (pr : ℤ) + (2 : ℤ) * ((m : ℕ) + 1) ≤ (w : ℤ) * a0 := by
        have h1 : t * pr + 2 * (m + 1) + w - 1 < w * (q1 + 1) := by
          have hdm := Nat.div_add_mod (t * pr + 2 * (m + 1) + w - 1) w
          have hml := Nat.mod_lt (t * pr + 2 * (m + 1) + w - 1) (by omega : 0 < w)
          rw [← hq1_def] at hdm
          nlinarith only [hdm, hml]
        dsimp only [a0]; omega
      have hhi : (w : ℤ) * b0 ≤ (t : ℤ) * (pr : ℤ) + (2 : ℤ) * (2 * (m : ℕ) + 1) := by
        have h1 : w * q2 ≤ t * pr + 2 * (2 * m + 1) := Nat.mul_div_le _ _
        have h2 : b0 ≤ q2 := Nat.sub_le _ 1
        have h3 : w * b0 ≤ w * q2 := Nat.mul_le_mul_left w h2
        omega
      have hcard := cond_sum_free_J_sub_Icc pr 2 w (t : ℤ) a0 b0 ha0_ge hb0_le hlo hhi
      have hba : 2 * m - 6 * w ≤ w * (b0 + 1 - a0) := by
        have h2 : w * q1 ≤ t * pr + 2 * (m + 1) + w - 1 := Nat.mul_div_le _ _
        have h3 : t * pr + 2 * (2 * m + 1) < w * (q2 + 1) := by
          have hdm := Nat.div_add_mod (t * pr + 2 * (2 * m + 1)) w
          have hml := Nat.mod_lt (t * pr + 2 * (2 * m + 1)) (by omega : 0 < w)
          rw [← hq2_def] at hdm
          nlinarith only [hdm, hml]
        have h2' : w * q1 ≤ t * pr + 2 * m + w + 1 := by omega
        have h3' : t * pr + 4 * m + 2 < w * q2 + w := by linarith
        have h4 : 1 ≤ q2 := (Nat.le_div_iff_mul_le (by omega : 0 < w)).mpr (by nlinarith only [hm_big, hwn, hw5])
        have h3w_lt_m : 3 * w < m := by nlinarith only [hm_big, hwn, hw5]
        have hq1_lt_q2 : q1 + 1 ≤ q2 := by
          have hlt : w * (q1 + 1) < w * (q2 + 1) := by
            have : w * (q1 + 1) = w * q1 + w := by ring
            have : w * (q2 + 1) = w * q2 + w := by ring
            omega
          exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt)
        have hsub : b0 + 1 - a0 = q2 - (q1 + 1) := by dsimp only [a0, b0]; omega
        rw [hsub]
        have hmul_sub : w * (q2 - (q1 + 1)) + w * q1 + w = w * q2 := by
          have h1 : w * (q2 - (q1 + 1)) + w * (q1 + 1) = w * q2 := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hq1_lt_q2]
          have h2e : w * (q1 + 1) = w * q1 + w := by ring
          omega
        omega
      have hw_card : w * (b0 + 1 - a0) ≤ w * (condJ pr 2 w (t : ℤ)).card := Nat.mul_le_mul_left w hcard
      nlinarith
    let Tsub : Finset ℤ := (Icc t_lo t_hi).image (fun t : ℕ => (t : ℤ))
    have hTsub_sub : Tsub ⊆ T_range := by
      intro x hx; rcases mem_image.mp hx with ⟨t, ht, rfl⟩
      have htr := mem_Icc.mp ht
      dsimp only [T_range, t_hi] at htr ⊢
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum_ge : (t_hi + 1 - t_lo) * (2 * m - 6 * w) ≤
        2 * w * (∑ t ∈ T_range, (condG pr 2 w t).card) + (t_hi + 1 - t_lo) * (2 * w) := by
      calc (t_hi + 1 - t_lo) * (2 * m - 6 * w)
          = ∑ _t ∈ Icc t_lo t_hi, (2 * m - 6 * w) := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        _ ≤ ∑ t ∈ Icc t_lo t_hi, (2 * w * (condG pr 2 w (t : ℤ)).card + 2 * w) := Finset.sum_le_sum hGt_ge
        _ = 2 * w * (∑ t ∈ Icc t_lo t_hi, (condG pr 2 w (t : ℤ)).card) + (t_hi + 1 - t_lo) * (2 * w) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        _ = 2 * w * (∑ t ∈ Tsub, (condG pr 2 w t).card) + (t_hi + 1 - t_lo) * (2 * w) := by
            congr 2; rw [Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)]
        _ ≤ 2 * w * (∑ t ∈ T_range, (condG pr 2 w t).card) + (t_hi + 1 - t_lo) * (2 * w) := by
            have := Nat.mul_le_mul_left (2 * w) (Finset.sum_le_sum_of_subset (f := fun t => (condG pr 2 w t).card) hTsub_sub)
            omega
    have hfinal_mul : (2 * w) * (19 * (m + 1)) ≤ (2 * w) * (100 * ∑ t ∈ T_range, (condG pr 2 w t).card) := by
      have hm6 : 6 * w ≤ 2 * m := by nlinarith
      have h1 : (t_hi + 1 - t_lo) * (2 * m) ≤ (t_hi + 1 - t_lo) * (2 * m - 6 * w) + (t_hi + 1 - t_lo) * (6 * w) := by
        zify [hm6]; ring_nf; linarith
      have hcnt_le : t_hi + 1 - t_lo ≤ w := by dsimp only [t_lo, t_hi]; omega
      nlinarith
    exact Nat.le_of_mul_le_mul_left hfinal_mul (by omega)

/-- Key elementary counting lemma for conditional Erdős sum-free sets:
for any `1 ≤ u, x ≤ n` with `x ≠ u`, `x ≠ 2 * u`, `u ≠ 2 * x`, and any prime
`pr = 3 * m + 2 > 1200 * n^2 + 1200`, at least `19/100` of the multipliers `a`
putting `u` in `[m+1, 2m+1] mod pr` also put `x` in `[m+1, 2m+1] mod pr`. -/
private lemma cond_sum_free_count (n pr u x : ℕ) (hpr_prime : pr.Prime)
    (hpr_mod : pr % 3 = 2) (hpr_big : 1200 * n ^ 2 + 1200 < pr)
    (hu1 : 1 ≤ u) (hun : u ≤ n) (hx1 : 1 ≤ x) (hxn : x ≤ n)
    (hne : x ≠ u) (hne1 : x ≠ 2 * u) (hne2 : u ≠ 2 * x) :
    let m := pr / 3
    let A_set := Icc 1 (pr - 1)
    let inS (a y : ℕ) : Prop := m + 1 ≤ (a * y) % pr ∧ (a * y) % pr ≤ 2 * m + 1
    19 * (m + 1) ≤ 100 * (A_set.filter (fun a => inS a u ∧ inS a x)).card := by
  intro m A_set inS
  have hpr_eq : pr = 3 * m + 2 := by dsimp only [m]; omega
  have hcop_case : ∀ v w : ℕ, 1 ≤ v → v < w → w ≤ n → Nat.Coprime v w → ¬ (v = 1 ∧ w = 2) →
      19 * (m + 1) ≤ 100 * (A_set.filter (fun a => inS a v ∧ inS a w)).card := by
    intro v w hv1 hvw hwn hcop hnot12
    have hsumG_le := cond_sum_free_sumG_le n pr v w hpr_prime hpr_mod hpr_big hv1 hvw hwn
    change ∑ t ∈ Icc (-(n : ℤ)) (n : ℤ), (condG pr v w t).card ≤
      (A_set.filter (fun a => inS a v ∧ inS a w)).card at hsumG_le
    have h19 : 19 * (m + 1) ≤ 100 * ∑ t ∈ Icc (-(n : ℤ)) (n : ℤ), (condG pr v w t).card := by
      by_cases hv3 : 3 ≤ v
      · exact cond_sum_free_caseA n pr v w hpr_prime hpr_mod hpr_big hv3 hvw hwn hcop
      · have hv12 : v = 1 ∨ v = 2 := by omega
        rcases hv12 with rfl | rfl
        · exact cond_sum_free_caseB n pr w hpr_mod hpr_big (by omega) hwn
        · exact cond_sum_free_caseC n pr w hpr_mod hpr_big hvw hwn hcop
    omega
  -- Step 2: Divide `(u, x)` by `g = Nat.gcd u x` and transport via `a ↦ (a * g) % pr`!
  let g := Nat.gcd u x
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left x hu1
  have hg_le : g ≤ n := le_trans (Nat.gcd_le_left x hu1) hun
  let v0 := u / g
  let w0 := x / g
  have huv0 : g * v0 = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u x)
  have hxw0 : g * w0 = x := Nat.mul_div_cancel' (Nat.gcd_dvd_right u x)
  have hcop0 : Nat.Coprime v0 w0 := Nat.coprime_div_gcd_div_gcd hg_pos
  have hv0_pos : 1 ≤ v0 := by nlinarith
  have hw0_pos : 1 ≤ w0 := by nlinarith
  have hv0_le : v0 ≤ n := by nlinarith
  have hw0_le : w0 ≤ n := by nlinarith
  have hne0 : v0 ≠ w0 := by intro h; apply hne; rw [← hxw0, ← huv0, h]
  have hne01 : w0 ≠ 2 * v0 := by intro h; apply hne1; nlinarith
  have hne02 : v0 ≠ 2 * w0 := by intro h; apply hne2; nlinarith
  -- Bijection `a ↦ (a * g) % pr` on `A_set` preserves the filtered cardinality!
  have hcard_eq : (A_set.filter (fun a => inS a u ∧ inS a x)).card =
      (A_set.filter (fun a => inS a v0 ∧ inS a w0)).card := by
    have : Fact pr.Prime := ⟨hpr_prime⟩
    have hg_lt : g < pr := by nlinarith
    have hg0 : (g : ZMod pr) ≠ 0 := by
      intro h0
      exact Nat.not_dvd_of_pos_of_lt hg_pos hg_lt ((ZMod.natCast_eq_zero_iff g pr).mp h0)
    refine Finset.card_bij (fun a _ => (a * g) % pr) ?_ ?_ ?_
    · intro a ha
      rcases mem_filter.mp ha with ⟨haA, hu_in, hx_in⟩
      have har := mem_Icc.mp haA
      have ha0 : (a : ZMod pr) ≠ 0 := by
        intro h0
        exact Nat.not_dvd_of_pos_of_lt har.1 (by omega) ((ZMod.natCast_eq_zero_iff a pr).mp h0)
      have hag0 : ((a * g : ℕ) : ZMod pr) ≠ 0 := by push_cast; exact mul_ne_zero ha0 hg0
      have hmod_pos : 1 ≤ (a * g) % pr := by
        have : (a * g) % pr ≠ 0 := fun h0 => hag0 ((ZMod.natCast_eq_zero_iff (a * g) pr).mpr (Nat.dvd_of_mod_eq_zero h0))
        omega
      have hmod_le : (a * g) % pr ≤ pr - 1 := by
        have := Nat.mod_lt (a * g) (by omega : 0 < pr); omega
      have hmv : ((a * g) % pr * v0) % pr = (a * u) % pr := by
        rw [Nat.mod_mul_mod, mul_assoc, huv0]
      have hmw : ((a * g) % pr * w0) % pr = (a * x) % pr := by
        rw [Nat.mod_mul_mod, mul_assoc, hxw0]
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hmod_pos, hmod_le⟩,
        ⟨⟨hmv.symm ▸ hu_in.1, hmv.symm ▸ hu_in.2⟩, ⟨hmw.symm ▸ hx_in.1, hmw.symm ▸ hx_in.2⟩⟩⟩
    · intro a1 ha1 a2 ha2 heq
      have ha1r := mem_Icc.mp (mem_filter.mp ha1).1
      have ha2r := mem_Icc.mp (mem_filter.mp ha2).1
      have hz : ((a1 * g : ℕ) : ZMod pr) = ((a2 * g : ℕ) : ZMod pr) := by
        rw [← ZMod.natCast_mod (a1 * g), ← ZMod.natCast_mod (a2 * g), heq]
      push_cast at hz
      have haeq := mul_right_cancel₀ hg0 hz
      have hv := congrArg ZMod.val haeq
      rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega : a1 < pr), Nat.mod_eq_of_lt (by omega : a2 < pr)] at hv
      exact hv
    · intro b hb
      rcases mem_filter.mp hb with ⟨hbA, hv_in, hw_in⟩
      have hbr := mem_Icc.mp hbA
      have hb0 : (b : ZMod pr) ≠ 0 := by
        intro h0
        exact Nat.not_dvd_of_pos_of_lt hbr.1 (by omega) ((ZMod.natCast_eq_zero_iff b pr).mp h0)
      let az : ZMod pr := (b : ZMod pr) * (g : ZMod pr)⁻¹
      have haz0 : az ≠ 0 := mul_ne_zero hb0 (inv_ne_zero hg0)
      let a := az.val
      have ha_pos : 1 ≤ a := by
        have : a ≠ 0 := fun h0 => haz0 ((ZMod.val_eq_zero az).mp h0); omega
      have ha_le : a ≤ pr - 1 := by have := ZMod.val_lt az; omega
      have hag : (a * g) % pr = b := by
        have hz : ((a * g : ℕ) : ZMod pr) = (b : ZMod pr) := by
          push_cast; dsimp only [a]
          rw [ZMod.natCast_zmod_val az]; dsimp only [az]
          rw [mul_assoc, inv_mul_cancel₀ hg0, mul_one]
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : b < pr)] at hval
        exact hval
      have hmu : (a * u) % pr = (b * v0) % pr := by
        rw [← huv0, ← mul_assoc, ← Nat.mod_mul_mod, hag]
      have hmx : (a * x) % pr = (b * w0) % pr := by
        rw [← hxw0, ← mul_assoc, ← Nat.mod_mul_mod, hag]
      exact ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨ha_pos, ha_le⟩,
        ⟨⟨hmu.symm ▸ hv_in.1, hmu.symm ▸ hv_in.2⟩, ⟨hmx.symm ▸ hw_in.1, hmx.symm ▸ hw_in.2⟩⟩⟩, hag⟩
  rw [hcard_eq]
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · exact hcop_case v0 w0 hv0_pos hlt hw0_le hcop0 (by rintro ⟨h1, h2⟩; omega)
  · have hsymm : A_set.filter (fun a => inS a v0 ∧ inS a w0) = A_set.filter (fun a => inS a w0 ∧ inS a v0) := by
      ext a; simp [and_comm]
    rw [hsymm]
    exact hcop_case w0 v0 hw0_pos hgt hv0_le hcop0.symm (by rintro ⟨h1, h2⟩; omega)

/-! ### Part 3: Walsh-Hadamard Fourier bounds for Case 2 -/

private def chi (T C : Finset ℕ) : ℝ :=
  (-1 : ℝ) ^ (T ∩ C).card

private lemma chi_comm (T C : Finset ℕ) : chi T C = chi C T := by
  unfold chi; rw [inter_comm]

private lemma chi_empty_left (C : Finset ℕ) : chi ∅ C = 1 := by
  simp [chi]

private lemma chi_empty_right (T : Finset ℕ) : chi T ∅ = 1 := by
  simp [chi]

private lemma card_inter_symmDiff (T C D : Finset ℕ) :
    (T ∩ symmDiff C D).card + 2 * (T ∩ C ∩ D).card = (T ∩ C).card + (T ∩ D).card := by
  have h1 : T ∩ symmDiff C D = ((T ∩ C) \ D) ∪ ((T ∩ D) \ C) := by
    ext x; simp only [mem_inter, mem_symmDiff, mem_union, mem_sdiff]; tauto
  have hdisj : Disjoint ((T ∩ C) \ D) ((T ∩ D) \ C) := by
    rw [disjoint_left]; intro x hx1 hx2
    exact (mem_sdiff.mp hx1).2 (mem_inter.mp (mem_sdiff.mp hx2).1).2
  have hC : T ∩ C = ((T ∩ C) \ D) ∪ (T ∩ C ∩ D) := by
    ext x; simp only [mem_inter, mem_union, mem_sdiff]; tauto
  have hCdisj : Disjoint ((T ∩ C) \ D) (T ∩ C ∩ D) := by
    rw [disjoint_left]; intro x hx1 hx2
    exact (mem_sdiff.mp hx1).2 (mem_inter.mp hx2).2
  have hD : T ∩ D = ((T ∩ D) \ C) ∪ (T ∩ C ∩ D) := by
    ext x; simp only [mem_inter, mem_union, mem_sdiff]; tauto
  have hDdisj : Disjoint ((T ∩ D) \ C) (T ∩ C ∩ D) := by
    rw [disjoint_left]; intro x hx1 hx2
    exact (mem_sdiff.mp hx1).2 (mem_inter.mp (mem_inter.mp hx2).1).2
  rw [h1, card_union_of_disjoint hdisj]
  have hcC : (T ∩ C).card = ((T ∩ C) \ D).card + (T ∩ C ∩ D).card := by
    conv_lhs => rw [hC]
    exact card_union_of_disjoint hCdisj
  have hcD : (T ∩ D).card = ((T ∩ D) \ C).card + (T ∩ C ∩ D).card := by
    conv_lhs => rw [hD]
    exact card_union_of_disjoint hDdisj
  omega

private lemma chi_symmDiff (T C D : Finset ℕ) :
    chi T (symmDiff C D) = chi T C * chi T D := by
  unfold chi
  rw [← pow_add, ← card_inter_symmDiff T C D, pow_add, pow_mul]
  norm_num

private lemma symmDiff_mem_powerset {H C D : Finset ℕ} (hC : C ⊆ H) (hD : D ⊆ H) :
    symmDiff C D ⊆ H := by
  intro x hx
  rcases mem_symmDiff.mp hx with ⟨hxC, _⟩ | ⟨hxD, _⟩
  · exact hC hxC
  · exact hD hxD

private lemma sum_chi_powerset (H T : Finset ℕ) (hTH : T ⊆ H) :
    ∑ C ∈ H.powerset, chi T C = if T = ∅ then (2 : ℝ) ^ H.card else 0 := by
  by_cases hT : T = ∅
  · subst hT; simp [chi_empty_left]
  · rw [if_neg hT]
    rcases nonempty_iff_ne_empty.mpr hT with ⟨x, hxT⟩
    have hxH : x ∈ H := hTH hxT
    have hbij : ∑ C ∈ H.powerset, chi T C = ∑ C ∈ H.powerset, chi T (symmDiff C {x}) := by
      refine Finset.sum_nbij (fun C => symmDiff C {x}) ?_ ?_ ?_ (fun C _ => by simp)
      · intro C hC
        exact mem_powerset.mpr (symmDiff_mem_powerset (mem_powerset.mp hC) (singleton_subset_iff.mpr hxH))
      · intro C1 _ C2 _ heq
        have := congrArg (fun S => symmDiff S {x}) heq
        simpa [symmDiff_assoc] using this
      · intro C hC
        refine ⟨symmDiff C {x}, mem_coe.mpr (mem_powerset.mpr
          (symmDiff_mem_powerset (mem_powerset.mp (mem_coe.mp hC)) (singleton_subset_iff.mpr hxH))), ?_⟩
        simp
    have hneg : ∀ C ∈ H.powerset, chi T (symmDiff C {x}) = - chi T C := by
      intro C _
      rw [chi_symmDiff]
      have hTx : T ∩ {x} = {x} := by
        ext y; simp only [mem_inter, mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hxT, h⟩⟩
      have hchix : chi T {x} = -1 := by unfold chi; rw [hTx]; simp
      rw [hchix]; ring
    have hsum_neg : ∑ C ∈ H.powerset, chi T C = - ∑ C ∈ H.powerset, chi T C := by
      calc ∑ C ∈ H.powerset, chi T C
          = ∑ C ∈ H.powerset, chi T (symmDiff C {x}) := hbij
        _ = ∑ C ∈ H.powerset, - chi T C := Finset.sum_congr rfl hneg
        _ = - ∑ C ∈ H.powerset, chi T C := Finset.sum_neg_distrib _
    linarith

private noncomputable def fhat (H : Finset ℕ) (f : Finset ℕ → ℝ) (T : Finset ℕ) : ℝ :=
  (∑ C ∈ H.powerset, f C * chi T C) / (2 : ℝ) ^ H.card

private lemma parseval_shift (H : Finset ℕ) (f g : Finset ℕ → ℝ) (D : Finset ℕ) (hDH : D ⊆ H) :
    ∑ T ∈ H.powerset, fhat H f T * fhat H g T * chi T D =
    (∑ C ∈ H.powerset, f C * g (symmDiff C D)) / (2 : ℝ) ^ H.card := by
  have h2ne : (2 : ℝ) ^ H.card ≠ 0 := by positivity
  have hmain : (∑ T ∈ H.powerset, (∑ C1 ∈ H.powerset, f C1 * chi T C1) *
      (∑ C2 ∈ H.powerset, g C2 * chi T C2) * chi T D) =
      (2 : ℝ) ^ H.card * ∑ C ∈ H.powerset, f C * g (symmDiff C D) := by
    have hexp : ∀ T ∈ H.powerset,
        (∑ C1 ∈ H.powerset, f C1 * chi T C1) * (∑ C2 ∈ H.powerset, g C2 * chi T C2) * chi T D =
        ∑ C1 ∈ H.powerset, ∑ C2 ∈ H.powerset, f C1 * g C2 * chi (symmDiff (symmDiff C1 C2) D) T := by
      intro T _
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro C1 _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro C2 _
      rw [chi_comm (symmDiff (symmDiff C1 C2) D) T, chi_symmDiff, chi_symmDiff]
      ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    have hsw : ∀ C1 ∈ H.powerset,
        (∑ T ∈ H.powerset, ∑ C2 ∈ H.powerset, f C1 * g C2 * chi (symmDiff (symmDiff C1 C2) D) T) =
        (2 : ℝ) ^ H.card * (f C1 * g (symmDiff C1 D)) := by
      intro C1 hC1
      rw [Finset.sum_comm]
      have hinner : ∀ C2 ∈ H.powerset,
          (∑ T ∈ H.powerset, f C1 * g C2 * chi (symmDiff (symmDiff C1 C2) D) T) =
          if C2 = symmDiff C1 D then (2 : ℝ) ^ H.card * (f C1 * g C2) else 0 := by
        intro C2 hC2
        rw [← Finset.mul_sum]
        have hsub : symmDiff (symmDiff C1 C2) D ⊆ H :=
          symmDiff_mem_powerset (symmDiff_mem_powerset (mem_powerset.mp hC1) (mem_powerset.mp hC2)) hDH
        rw [sum_chi_powerset H _ hsub]
        have hiff : symmDiff (symmDiff C1 C2) D = ∅ ↔ C2 = symmDiff C1 D := by
          rw [← Finset.bot_eq_empty, symmDiff_eq_bot]
          constructor
          · intro h
            have := congrArg (symmDiff C1) h
            simpa [symmDiff_assoc] using this
          · intro h
            rw [h, ← symmDiff_assoc, symmDiff_self, bot_symmDiff]
        split_ifs with h1 h2 h3
        · ring
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h3) h1
        · ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      rw [if_pos (mem_powerset.mpr (symmDiff_mem_powerset (mem_powerset.mp hC1) hDH))]
    rw [Finset.sum_congr rfl hsw, ← Finset.mul_sum]
  calc ∑ T ∈ H.powerset, fhat H f T * fhat H g T * chi T D
      = ∑ T ∈ H.powerset, ((∑ C1 ∈ H.powerset, f C1 * chi T C1) *
          (∑ C2 ∈ H.powerset, g C2 * chi T C2) * chi T D) / ((2 : ℝ) ^ H.card * (2 : ℝ) ^ H.card) := by
        apply Finset.sum_congr rfl; intro T _; unfold fhat; ring
    _ = (∑ T ∈ H.powerset, (∑ C1 ∈ H.powerset, f C1 * chi T C1) *
          (∑ C2 ∈ H.powerset, g C2 * chi T C2) * chi T D) / ((2 : ℝ) ^ H.card * (2 : ℝ) ^ H.card) := by
        rw [← Finset.sum_div]
    _ = ((2 : ℝ) ^ H.card * ∑ C ∈ H.powerset, f C * g (symmDiff C D)) /
          ((2 : ℝ) ^ H.card * (2 : ℝ) ^ H.card) := by rw [hmain]
    _ = (∑ C ∈ H.powerset, f C * g (symmDiff C D)) / (2 : ℝ) ^ H.card := by
        field_simp

private lemma sum_chi_sdiff_powerset (H S T : Finset ℕ) (_hSH : S ⊆ H) (hTH : T ⊆ H) :
    ∑ S' ∈ S.powerset, chi T (H \ S') =
    if T ∩ S = ∅ then (-1 : ℝ) ^ T.card * (2 : ℝ) ^ S.card else 0 := by
  have hterm : ∀ S' ∈ S.powerset, chi T (H \ S') = (-1 : ℝ) ^ T.card * chi (T ∩ S) S' := by
    intro S' hS'
    have hS'S : S' ⊆ S := mem_powerset.mp hS'
    have h1 : T ∩ (H \ S') = T \ S' := by
      ext x; simp only [mem_inter, mem_sdiff]
      exact ⟨fun ⟨hT, _, hns⟩ => ⟨hT, hns⟩, fun ⟨hT, hns⟩ => ⟨hT, hTH hT, hns⟩⟩
    have h2 : (T ∩ S) ∩ S' = T ∩ S' := by
      ext x; simp only [mem_inter]
      exact ⟨fun ⟨⟨hT, _⟩, hS'x⟩ => ⟨hT, hS'x⟩, fun ⟨hT, hS'x⟩ => ⟨⟨hT, hS'S hS'x⟩, hS'x⟩⟩
    have hcard : (T \ S').card + (T ∩ S').card = T.card := by rw [card_sdiff_add_card_inter]
    unfold chi
    rw [h1, h2]
    have hmul : (-1 : ℝ) ^ (T \ S').card * ((-1 : ℝ) ^ (T ∩ S').card * (-1 : ℝ) ^ (T ∩ S').card) =
        (-1 : ℝ) ^ T.card * (-1 : ℝ) ^ (T ∩ S').card := by
      rw [← mul_assoc, ← pow_add, hcard]
    have hsq : (-1 : ℝ) ^ (T ∩ S').card * (-1 : ℝ) ^ (T ∩ S').card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hsq, mul_one] at hmul
    exact hmul
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_chi_powerset S (T ∩ S) inter_subset_right]
  split_ifs <;> ring

/-- Master shifted-eigenvalue Fourier bound:
Suppose `F1, F2 ⊆ H.powerset` and `A_idx` is a nonempty finite index set with subsets
`Sa a ⊆ H` such that:
(1) for every `C1 ∈ F1, C2 ∈ F2`, `C1 ∩ C2 ≠ ∅` (so `S' = ∅` is forbidden),
(2) for every `a ∈ A_idx`, `S' ⊆ Sa a`, `C1 ∈ F1`, `C2 ∈ F2`, `¬ (C1 ∩ C2 ⊆ S')`,
(3) for every nonempty `T ⊆ H`, `#{a ∈ A_idx | T ∩ Sa a = ∅} ≤ c * |A_idx|` with `0 < c < 2`.
Then combining the `S' = ∅` identity with the averaged `S' ⊆ Sa a` identity gives
`(2 - c)^2 * p * q ≤ c^2 * (1 - p) * (1 - q)`. -/
private lemma fourier_shifted_bound (H : Finset ℕ) (F1 F2 : Finset (Finset ℕ))
    (hF1 : F1 ⊆ H.powerset) (hF2 : F2 ⊆ H.powerset)
    (A_idx : Finset ℕ) (hAne : A_idx.Nonempty) (Sa : ℕ → Finset ℕ) (hSa : ∀ a ∈ A_idx, Sa a ⊆ H)
    (hforbid0 : ∀ C1 ∈ F1, ∀ C2 ∈ F2, C1 ∩ C2 ≠ ∅)
    (hforbid : ∀ a ∈ A_idx, ∀ S' ⊆ Sa a, ∀ C1 ∈ F1, ∀ C2 ∈ F2, ¬ (C1 ∩ C2 ⊆ S'))
    (c : ℝ) (_hc0 : 0 ≤ c) (hc2 : c < 2)
    (hprob : ∀ T ∈ H.powerset.erase ∅,
      ((A_idx.filter (fun a => T ∩ Sa a = ∅)).card : ℝ) ≤ c * (A_idx.card : ℝ)) :
    let p := (F1.card : ℝ) / (2 : ℝ) ^ H.card
    let q := (F2.card : ℝ) / (2 : ℝ) ^ H.card
    (2 - c) ^ 2 * (p * q) ≤ c ^ 2 * ((1 - p) * (1 - q)) := by
  intro p q
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ H.card := by positivity
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) h2pos.le
  have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) h2pos.le
  have hp1 : p ≤ 1 := by
    rw [div_le_one h2pos]
    have := card_le_card hF1; rw [card_powerset] at this; exact_mod_cast this
  have hq1 : q ≤ 1 := by
    rw [div_le_one h2pos]
    have := card_le_card hF2; rw [card_powerset] at this; exact_mod_cast this
  by_cases hpz : p = 0
  · rw [hpz]; simp; positivity
  by_cases hqz : q = 0
  · rw [hqz]; simp; positivity
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
  have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqz)
  have hApos : (0 : ℝ) < (A_idx.card : ℝ) := by exact_mod_cast hAne.card_pos
  let f : Finset ℕ → ℝ := fun C => if C ∈ F1 then 1 else 0
  let g : Finset ℕ → ℝ := fun C => if C ∈ F2 then 1 else 0
  have hfhat0 : fhat H f ∅ = p := by
    unfold fhat; simp only [chi_empty_left, mul_one]
    have hsumf : ∑ C ∈ H.powerset, f C = (F1.card : ℝ) := by
      dsimp only [f]; rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hF1]
    rw [hsumf]
  have hghat0 : fhat H g ∅ = q := by
    unfold fhat; simp only [chi_empty_left, mul_one]
    have hsumg : ∑ C ∈ H.powerset, g C = (F2.card : ℝ) := by
      dsimp only [g]; rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hF2]
    rw [hsumg]
  -- Helper: `C ∩ symmDiff C (H \ S') ⊆ S'` for `C ⊆ H`.
  have hinter_sdiff : ∀ C S' : Finset ℕ, C ⊆ H → C ∩ symmDiff C (H \ S') ⊆ S' := by
    intro C S' hCH x hx
    rcases mem_inter.mp hx with ⟨hxC, hxSD⟩
    rcases mem_symmDiff.mp hxSD with ⟨_, hxnot⟩ | ⟨_, hxnot⟩
    · by_contra hxnotS'
      exact hxnot (mem_sdiff.mpr ⟨hCH hxC, hxnotS'⟩)
    · exact absurd hxC hxnot
  -- Identity 1: from `S' = ∅` (`D = H`, since `chi T H = (-1)^T.card`):
  have hid0 : ∑ T ∈ H.powerset, fhat H f T * fhat H g T * (-1 : ℝ) ^ T.card = 0 := by
    have h1 := parseval_shift H f g H Subset.rfl
    have hchiH : ∀ T ∈ H.powerset, chi T H = (-1 : ℝ) ^ T.card := by
      intro T hT; unfold chi; rw [inter_eq_left.mpr (mem_powerset.mp hT)]
    rw [Finset.sum_congr rfl (fun T hT => by rw [hchiH T hT])] at h1
    rw [h1]; apply div_eq_zero_iff.mpr; left
    apply Finset.sum_eq_zero; intro C hC
    by_cases hC1 : C ∈ F1
    · by_cases hC2 : symmDiff C H ∈ F2
      · exfalso
        have hsub : C ∩ symmDiff C H ⊆ ∅ := by
          simpa using hinter_sdiff C ∅ (mem_powerset.mp hC)
        exact hforbid0 C hC1 (symmDiff C H) hC2 (subset_empty.mp hsub)
      · simp [f, g, hC1, hC2]
    · simp [f, hC1]
  -- Identity 2: averaged over `a ∈ A_idx` and `S' ⊆ Sa a`:
  let alpha (T : Finset ℕ) : ℝ :=
    ((A_idx.filter (fun a => T ∩ Sa a = ∅)).card : ℝ) / (A_idx.card : ℝ)
  have hidA : ∑ T ∈ H.powerset, fhat H f T * fhat H g T * ((-1 : ℝ) ^ T.card * alpha T) = 0 := by
    have ha_zero : ∀ a ∈ A_idx,
        ∑ T ∈ H.powerset, fhat H f T * fhat H g T *
          (if T ∩ Sa a = ∅ then (-1 : ℝ) ^ T.card else 0) = 0 := by
      intro a ha
      have hsumS' : ∑ S' ∈ (Sa a).powerset,
          ∑ T ∈ H.powerset, fhat H f T * fhat H g T * chi T (H \ S') = 0 := by
        apply Finset.sum_eq_zero; intro S' hS'
        rw [parseval_shift H f g (H \ S') sdiff_subset]
        apply div_eq_zero_iff.mpr; left
        apply Finset.sum_eq_zero; intro C hC
        by_cases hC1 : C ∈ F1
        · by_cases hC2 : symmDiff C (H \ S') ∈ F2
          · exfalso
            exact hforbid a ha S' (mem_powerset.mp hS') C hC1 _ hC2
              (hinter_sdiff C S' (mem_powerset.mp hC))
          · simp [f, g, hC1, hC2]
        · simp [f, hC1]
      rw [Finset.sum_comm] at hsumS'
      have hre : ∀ T ∈ H.powerset,
          (∑ S' ∈ (Sa a).powerset, fhat H f T * fhat H g T * chi T (H \ S')) =
          (2 : ℝ) ^ (Sa a).card * (fhat H f T * fhat H g T *
            (if T ∩ Sa a = ∅ then (-1 : ℝ) ^ T.card else 0)) := by
        intro T hT
        rw [← Finset.mul_sum, sum_chi_sdiff_powerset H (Sa a) T (hSa a ha) (mem_powerset.mp hT)]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hre, ← Finset.mul_sum] at hsumS'
      exact (mul_eq_zero.mp hsumS').resolve_left (by positivity)
    have htot := Finset.sum_eq_zero ha_zero
    rw [Finset.sum_comm] at htot
    have hrew : ∑ T ∈ H.powerset, fhat H f T * fhat H g T * ((-1 : ℝ) ^ T.card * alpha T) =
        (∑ T ∈ H.powerset, ∑ a ∈ A_idx, fhat H f T * fhat H g T *
          (if T ∩ Sa a = ∅ then (-1 : ℝ) ^ T.card else 0)) / (A_idx.card : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro T _
      rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      dsimp only [alpha]; ring
    rw [hrew, htot, zero_div]
  -- Subtract `(c / 2) * hid0` from `hidA`!
  have hcomb : ∑ T ∈ H.powerset, fhat H f T * fhat H g T *
      ((-1 : ℝ) ^ T.card * (alpha T - c / 2)) = 0 := by
    have hlin : ∑ T ∈ H.powerset, fhat H f T * fhat H g T *
        ((-1 : ℝ) ^ T.card * (alpha T - c / 2)) =
        (∑ T ∈ H.powerset, fhat H f T * fhat H g T * ((-1 : ℝ) ^ T.card * alpha T)) -
        (c / 2) * (∑ T ∈ H.powerset, fhat H f T * fhat H g T * (-1 : ℝ) ^ T.card) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro T _; ring
    rw [hlin, hidA, hid0]; ring
  have halpha0 : alpha ∅ = 1 := by
    dsimp only [alpha]; simp only [empty_inter, filter_true]; exact div_self hApos.ne'
  have hsplit := Finset.add_sum_erase H.powerset
    (fun T => fhat H f T * fhat H g T * ((-1 : ℝ) ^ T.card * (alpha T - c / 2)))
    (empty_mem_powerset H)
  rw [hfhat0, hghat0, halpha0, card_empty, pow_zero, one_mul, hcomb] at hsplit
  -- Parseval on `f` and `g`:
  have hpars_f : ∑ T ∈ H.powerset.erase ∅, (fhat H f T) ^ 2 = p * (1 - p) := by
    have hp_all := parseval_shift H f f ∅ (empty_subset H)
    simp only [chi_empty_right, mul_one] at hp_all
    have hsd0 : ∀ C : Finset ℕ, symmDiff C ∅ = C := fun C => by
      rw [← Finset.bot_eq_empty, symmDiff_bot]
    simp_rw [hsd0] at hp_all
    have hsumf2 : ∑ C ∈ H.powerset, f C * f C = (F1.card : ℝ) := by
      have hff : ∀ C ∈ H.powerset, f C * f C = f C := fun C _ => by dsimp only [f]; split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hff]
      dsimp only [f]; rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hF1]
    rw [hsumf2] at hp_all
    change ∑ T ∈ H.powerset, fhat H f T * fhat H f T = p at hp_all
    have hs := Finset.add_sum_erase H.powerset (fun T => fhat H f T * fhat H f T) (empty_mem_powerset H)
    rw [hfhat0] at hs
    rw [Finset.sum_congr rfl (fun T _ => sq (fhat H f T))]; linarith
  have hpars_g : ∑ T ∈ H.powerset.erase ∅, (fhat H g T) ^ 2 = q * (1 - q) := by
    have hq_all := parseval_shift H g g ∅ (empty_subset H)
    simp only [chi_empty_right, mul_one] at hq_all
    have hsd0 : ∀ C : Finset ℕ, symmDiff C ∅ = C := fun C => by
      rw [← Finset.bot_eq_empty, symmDiff_bot]
    simp_rw [hsd0] at hq_all
    have hsumg2 : ∑ C ∈ H.powerset, g C * g C = (F2.card : ℝ) := by
      have hgg : ∀ C ∈ H.powerset, g C * g C = g C := fun C _ => by dsimp only [g]; split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hgg]
      dsimp only [g]; rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hF2]
    rw [hsumg2] at hq_all
    change ∑ T ∈ H.powerset, fhat H g T * fhat H g T = q at hq_all
    have hs := Finset.add_sum_erase H.powerset (fun T => fhat H g T * fhat H g T) (empty_mem_powerset H)
    rw [hghat0] at hs
    rw [Finset.sum_congr rfl (fun T _ => sq (fhat H g T))]; linarith
  -- Bound `|(-1)^|T| * (alpha T - c / 2)| ≤ c / 2` for every nonempty `T`:
  have hlam_le : ∀ T ∈ H.powerset.erase ∅, |(-1 : ℝ) ^ T.card * (alpha T - c / 2)| ≤ c / 2 := by
    intro T hT
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_le]
    have ha0 : 0 ≤ alpha T := div_nonneg (Nat.cast_nonneg _) hApos.le
    have hac : alpha T ≤ c := (div_le_iff₀ hApos).mpr (hprob T hT)
    constructor <;> linarith
  have hpq_le : (1 - c / 2) * (p * q) ≤ (c / 2) * ∑ T ∈ H.powerset.erase ∅, |fhat H f T| * |fhat H g T| := by
    have heq : (1 - c / 2) * (p * q) =
        - ∑ T ∈ H.powerset.erase ∅, fhat H f T * fhat H g T * ((-1 : ℝ) ^ T.card * (alpha T - c / 2)) := by
      linarith
    calc (1 - c / 2) * (p * q)
        = |(1 - c / 2) * (p * q)| := (abs_of_nonneg (mul_nonneg (by linarith) (mul_nonneg hp0 hq0))).symm
      _ = |∑ T ∈ H.powerset.erase ∅, fhat H f T * fhat H g T * ((-1 : ℝ) ^ T.card * (alpha T - c / 2))| := by
          rw [heq, abs_neg]
      _ ≤ ∑ T ∈ H.powerset.erase ∅, |fhat H f T * fhat H g T * ((-1 : ℝ) ^ T.card * (alpha T - c / 2))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ T ∈ H.powerset.erase ∅, (c / 2) * (|fhat H f T| * |fhat H g T|) := by
          apply Finset.sum_le_sum; intro T hT
          rw [abs_mul, abs_mul]
          have hlt := hlam_le T hT
          have hnn : 0 ≤ |fhat H f T| * |fhat H g T| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
          nlinarith
      _ = (c / 2) * ∑ T ∈ H.powerset.erase ∅, |fhat H f T| * |fhat H g T| := (Finset.mul_sum _ _ _).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (H.powerset.erase ∅)
    (fun T => |fhat H f T|) (fun T => |fhat H g T|)
  simp only [sq_abs] at hcs
  rw [hpars_f, hpars_g] at hcs
  have hsq : ((1 - c / 2) * (p * q)) ^ 2 ≤ (c / 2) ^ 2 * (p * (1 - p) * (q * (1 - q))) := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (by linarith) (mul_nonneg hp0 hq0)) hpq_le 2
    have h2 : ((c / 2) * ∑ T ∈ H.powerset.erase ∅, |fhat H f T| * |fhat H g T|) ^ 2 =
        (c / 2) ^ 2 * (∑ T ∈ H.powerset.erase ∅, |fhat H f T| * |fhat H g T|) ^ 2 := mul_pow _ _ 2
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg (c / 2)))
  nlinarith [mul_pos hp_pos hq_pos]

/-- Complement pairing bound `p + q ≤ 1` whenever `C1 ∩ C2 ≠ ∅` for all `C1 ∈ F1, C2 ∈ F2`. -/
private lemma complement_density_bound (H : Finset ℕ) (F1 F2 : Finset (Finset ℕ))
    (hF1 : F1 ⊆ H.powerset) (hF2 : F2 ⊆ H.powerset)
    (hinter : ∀ C1 ∈ F1, ∀ C2 ∈ F2, C1 ∩ C2 ≠ ∅) :
    (F1.card : ℝ) / (2 : ℝ) ^ H.card + (F2.card : ℝ) / (2 : ℝ) ^ H.card ≤ 1 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ H.card := by positivity
  rw [← add_div, div_le_one h2pos]
  let F2c := F2.image (fun C => H \ C)
  have hF2c_card : F2c.card = F2.card := by
    apply card_image_of_injOn
    intro C1 hC1 C2 hC2 heq
    have := congrArg (fun S => H \ S) heq
    simpa [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (hF2 (mem_coe.mp hC1))),
           Finset.sdiff_sdiff_eq_self (mem_powerset.mp (hF2 (mem_coe.mp hC2)))] using this
  have hdisj : Disjoint F1 F2c := by
    rw [disjoint_left]; intro C hC1 hC2c
    rcases mem_image.mp hC2c with ⟨D, hD, rfl⟩
    exact hinter (H \ D) hC1 D hD (by ext x; simp)
  have hsub : F1 ∪ F2c ⊆ H.powerset := union_subset hF1 (by
    intro S hS; rcases mem_image.mp hS with ⟨D, _, rfl⟩; exact mem_powerset.mpr sdiff_subset)
  have hnat : F1.card + F2.card ≤ 2 ^ H.card := by
    calc F1.card + F2.card = (F1 ∪ F2c).card := by rw [card_union_of_disjoint hdisj, hF2c_card]
      _ ≤ H.powerset.card := card_le_card hsub
      _ = 2 ^ H.card := card_powerset H
  exact_mod_cast hnat

/-- Unconditional cross-sum-intersecting bound: `p + q + 3 * p * q ≤ 1` (`c_eff = 1/2`). -/
private lemma edge02_bound (n : ℕ) (H : Finset ℕ) (hHn : H ⊆ Icc 1 n)
    (F1 F2 : Finset (Finset ℕ)) (hF1 : F1 ⊆ H.powerset) (hF2 : F2 ⊆ H.powerset)
    (hcross : ∀ C1 ∈ F1, ∀ C2 ∈ F2, HasSum (C1 ∩ C2)) :
    let p := (F1.card : ℝ) / (2 : ℝ) ^ H.card
    let q := (F2.card : ℝ) / (2 : ℝ) ^ H.card
    p + q + 3 * p * q ≤ 1 := by
  intro p q
  obtain ⟨pr, hpr_prime, hpr_gt, hpr_mod⟩ := exists_prime_gt_mod_three n
  let m := pr / 3
  have hpr_eq : pr = 3 * m + 2 := by dsimp only [m]; omega
  let A_set := Icc 1 (pr - 1)
  have hAne : A_set.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hAcard : A_set.card = 3 * m + 1 := by dsimp only [A_set]; rw [Nat.card_Icc]; omega
  let Sa (a : ℕ) : Finset ℕ := H.filter (fun x => m + 1 ≤ (a * x) % pr ∧ (a * x) % pr ≤ 2 * m + 1)
  have hSa_sf : ∀ a, IsSumFree (Sa a) := by
    intro a x hx y hy hxy
    have hxr := (mem_filter.mp hx).2; have hyr := (mem_filter.mp hy).2; have hxyr := (mem_filter.mp hxy).2
    have hmod : (a * (x + y)) % pr = ((a * x) % pr + (a * y) % pr) % pr := by rw [mul_add, Nat.add_mod]
    rw [hmod] at hxyr
    by_cases hlt : (a * x) % pr + (a * y) % pr < pr
    · rw [Nat.mod_eq_of_lt hlt] at hxyr; omega
    · have hmod2 : ((a * x) % pr + (a * y) % pr) % pr = (a * x) % pr + (a * y) % pr - pr := by
        rw [Nat.mod_eq_sub_mod (not_lt.mp hlt), Nat.mod_eq_of_lt (by omega)]
      rw [hmod2] at hxyr; omega
  have hfb := fourier_shifted_bound H F1 F2 hF1 hF2 A_set hAne Sa (fun _ _ => filter_subset _ _)
    (fun C1 hC1 C2 hC2 hempty => by
      rcases hcross C1 hC1 C2 hC2 with ⟨x, hx, _⟩
      rw [hempty] at hx; exact notMem_empty x hx)
    (fun a _ S' hS' C1 hC1 C2 hC2 hsub =>
      not_hasSum_of_isSumFree (isSumFree_subset hS' (hSa_sf a)) (hasSum_mono hsub (hcross C1 hC1 C2 hC2)))
    ((2 : ℝ) / 3) (by norm_num) (by norm_num) (fun T hT => by
      have hTne : T ≠ ∅ := (mem_erase.mp hT).1
      have hTH : T ⊆ H := mem_powerset.mp (mem_erase.mp hT).2
      rcases nonempty_iff_ne_empty.mpr hTne with ⟨x, hxT⟩
      have hxH : x ∈ H := hTH hxT
      have hxr := mem_Icc.mp (hHn hxH)
      have : Fact pr.Prime := ⟨hpr_prime⟩
      have hx0 : (x : ZMod pr) ≠ 0 := by
        intro h0
        exact Nat.not_dvd_of_pos_of_lt hxr.1 (lt_of_le_of_lt hxr.2 hpr_gt)
          ((ZMod.natCast_eq_zero_iff x pr).mp h0)
      have hhit : (A_set.filter (fun a => x ∈ Sa a)).card = m + 1 := by
        have himg : (A_set.filter (fun a => x ∈ Sa a)).image (fun a => (a * x) % pr) =
            Icc (m + 1) (2 * m + 1) := by
          ext r; simp only [mem_image, mem_filter, A_set, mem_Icc, Sa]
          constructor
          · rintro ⟨a, ⟨_, _, h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
          · rintro ⟨hr1, hr2⟩
            let az : ZMod pr := (r : ZMod pr) * (x : ZMod pr)⁻¹
            have haz0 : az ≠ 0 := mul_ne_zero (fun hr0 =>
              Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff r pr).mp hr0))
              (inv_ne_zero hx0)
            let a := az.val
            have ha1 : 1 ≤ a := by have : a ≠ 0 := fun h0 => haz0 ((ZMod.val_eq_zero az).mp h0); omega
            have ha2 : a ≤ pr - 1 := by have := ZMod.val_lt az; omega
            have hax : (a * x) % pr = r := by
              have hz : ((a * x : ℕ) : ZMod pr) = (r : ZMod pr) := by
                push_cast; rw [ZMod.natCast_zmod_val az]; dsimp only [az]
                rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one]
              have hv := congrArg ZMod.val hz
              rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : r < pr)] at hv
              exact hv
            exact ⟨a, ⟨⟨ha1, ha2⟩, hxH, hax.symm ▸ hr1, hax.symm ▸ hr2⟩, hax⟩
        have hinj : Set.InjOn (fun a => (a * x) % pr) (A_set.filter (fun a => x ∈ Sa a)) := by
          intro a1 ha1 a2 ha2 heq
          dsimp only at heq
          have ha1r := mem_Icc.mp (mem_filter.mp ha1).1
          have ha2r := mem_Icc.mp (mem_filter.mp ha2).1
          have hz : ((a1 * x : ℕ) : ZMod pr) = ((a2 * x : ℕ) : ZMod pr) := by
            rw [← ZMod.natCast_mod (a1 * x), ← ZMod.natCast_mod (a2 * x), heq]
          push_cast at hz
          have haeq := mul_right_cancel₀ hx0 hz
          have hv := congrArg ZMod.val haeq
          rw [ZMod.val_natCast, ZMod.val_natCast,
              Nat.mod_eq_of_lt (by omega : a1 < pr), Nat.mod_eq_of_lt (by omega : a2 < pr)] at hv
          exact hv
        rw [← card_image_of_injOn hinj, himg, Nat.card_Icc]; omega
      have hdisj_le : (A_set.filter (fun a => T ∩ Sa a = ∅)).card ≤ 2 * m := by
        have hsub : A_set.filter (fun a => T ∩ Sa a = ∅) ⊆ A_set.filter (fun a => x ∉ Sa a) := by
          intro a ha; rcases mem_filter.mp ha with ⟨haA, hTe⟩
          refine mem_filter.mpr ⟨haA, fun hxS => ?_⟩
          have : x ∈ T ∩ Sa a := mem_inter.mpr ⟨hxT, hxS⟩
          rw [hTe] at this; exact notMem_empty x this
        have hcompl := Finset.card_filter_add_card_filter_not (s := A_set) (fun a => x ∈ Sa a)
        have h1 := card_le_card hsub
        omega
      have hcast : ((A_set.filter (fun a => T ∩ Sa a = ∅)).card : ℝ) ≤ (2 * m : ℝ) := by
        exact_mod_cast hdisj_le
      rw [hAcard]; push_cast; linarith)
  dsimp only at hfb
  linarith

/-- Conditional singleton-intersection bound for `u ∈ {2a, 4a}` (where `u/2, u, 2u ∉ H`):
gives `49 * p + 49 * q + 51 * p * q ≤ 49` (`c_eff ≤ 7/10`). -/
private lemma edge_singleton_bound (n u : ℕ) (H : Finset ℕ) (hHn : H ⊆ Icc 1 n)
    (hu1 : 1 ≤ u) (hun : u ≤ n) (hu_no : ∀ x ∈ H, x ≠ u ∧ x ≠ 2 * u ∧ u ≠ 2 * x)
    (F1 F2 : Finset (Finset ℕ)) (hF1 : F1 ⊆ H.powerset) (hF2 : F2 ⊆ H.powerset)
    (hcross : ∀ C1 ∈ F1, ∀ C2 ∈ F2, HasSum (insert u (C1 ∩ C2))) :
    let p := (F1.card : ℝ) / (2 : ℝ) ^ H.card
    let q := (F2.card : ℝ) / (2 : ℝ) ^ H.card
    49 * p + 49 * q + 51 * p * q ≤ 49 := by
  intro p q
  obtain ⟨pr, hpr_prime, hpr_big, hpr_mod⟩ := exists_prime_gt_mod_three (1200 * n ^ 2 + 1200)
  let m := pr / 3
  have hpr_eq : pr = 3 * m + 2 := by dsimp only [m]; omega
  have hpr_gt : n < pr := by nlinarith
  let A_all := Icc 1 (pr - 1)
  let inS (a y : ℕ) : Prop := m + 1 ≤ (a * y) % pr ∧ (a * y) % pr ≤ 2 * m + 1
  let A_u := A_all.filter (fun a => inS a u)
  -- `A_u.card = m + 1`!
  have hAu_card : A_u.card = m + 1 := by
    have : Fact pr.Prime := ⟨hpr_prime⟩
    have hu0 : (u : ZMod pr) ≠ 0 := by
      intro h0
      exact Nat.not_dvd_of_pos_of_lt hu1 (lt_of_le_of_lt hun hpr_gt)
        ((ZMod.natCast_eq_zero_iff u pr).mp h0)
    have himg : A_u.image (fun a => (a * u) % pr) = Icc (m + 1) (2 * m + 1) := by
      ext r; simp only [mem_image, A_u, mem_filter, A_all, mem_Icc, inS]
      constructor
      · rintro ⟨a, ⟨_, h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
      · rintro ⟨hr1, hr2⟩
        let az : ZMod pr := (r : ZMod pr) * (u : ZMod pr)⁻¹
        have haz0 : az ≠ 0 := mul_ne_zero (fun hr0 =>
          Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff r pr).mp hr0))
          (inv_ne_zero hu0)
        let a := az.val
        have ha1 : 1 ≤ a := by have : a ≠ 0 := fun h0 => haz0 ((ZMod.val_eq_zero az).mp h0); omega
        have ha2 : a ≤ pr - 1 := by have := ZMod.val_lt az; omega
        have hau : (a * u) % pr = r := by
          have hz : ((a * u : ℕ) : ZMod pr) = (r : ZMod pr) := by
            push_cast; rw [ZMod.natCast_zmod_val az]; dsimp only [az]
            rw [mul_assoc, inv_mul_cancel₀ hu0, mul_one]
          have hv := congrArg ZMod.val hz
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : r < pr)] at hv
          exact hv
        exact ⟨a, ⟨⟨ha1, ha2⟩, hau.symm ▸ hr1, hau.symm ▸ hr2⟩, hau⟩
    have hinj : Set.InjOn (fun a => (a * u) % pr) A_u := by
      intro a1 ha1 a2 ha2 heq
      dsimp only at heq
      have ha1r := mem_Icc.mp (mem_filter.mp ha1).1
      have ha2r := mem_Icc.mp (mem_filter.mp ha2).1
      have hz : ((a1 * u : ℕ) : ZMod pr) = ((a2 * u : ℕ) : ZMod pr) := by
        rw [← ZMod.natCast_mod (a1 * u), ← ZMod.natCast_mod (a2 * u), heq]
      push_cast at hz
      have haeq := mul_right_cancel₀ hu0 hz
      have hv := congrArg ZMod.val haeq
      rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega : a1 < pr), Nat.mod_eq_of_lt (by omega : a2 < pr)] at hv
      exact hv
    rw [← card_image_of_injOn hinj, himg, Nat.card_Icc]; omega
  have hAu_ne : A_u.Nonempty := card_pos.mp (by omega)
  let Sa (a : ℕ) : Finset ℕ := H.filter (fun x => inS a x)
  -- For `a ∈ A_u`, `insert u (Sa a)` is sum-free!
  have hSa_sf : ∀ a ∈ A_u, IsSumFree (insert u (Sa a)) := by
    intro a ha x hx y hy hxy
    have hau : inS a u := (mem_filter.mp ha).2
    have hxin : inS a x := by
      rcases mem_insert.mp hx with rfl | hxS
      · exact hau
      · exact (mem_filter.mp hxS).2
    have hyin : inS a y := by
      rcases mem_insert.mp hy with rfl | hyS
      · exact hau
      · exact (mem_filter.mp hyS).2
    have hxyin : inS a (x + y) := by
      rcases mem_insert.mp hxy with h | hxyS
      · exact h ▸ hau
      · exact (mem_filter.mp hxyS).2
    have hmod : (a * (x + y)) % pr = ((a * x) % pr + (a * y) % pr) % pr := by rw [mul_add, Nat.add_mod]
    dsimp only [inS] at hxin hyin hxyin
    rw [hmod] at hxyin
    by_cases hlt : (a * x) % pr + (a * y) % pr < pr
    · rw [Nat.mod_eq_of_lt hlt] at hxyin; omega
    · have hmod2 : ((a * x) % pr + (a * y) % pr) % pr = (a * x) % pr + (a * y) % pr - pr := by
        rw [Nat.mod_eq_sub_mod (not_lt.mp hlt), Nat.mod_eq_of_lt (by omega)]
      rw [hmod2] at hxyin; omega
  have hfb := fourier_shifted_bound H F1 F2 hF1 hF2 A_u hAu_ne Sa (fun _ _ => filter_subset _ _)
    (fun C1 hC1 C2 hC2 hempty => by
      have hhs := hcross C1 hC1 C2 hC2
      rw [hempty] at hhs
      rcases hhs with ⟨x, hx, y, hy, z, hz, hxyz⟩
      simp only [mem_insert, notMem_empty, or_false] at hx hy hz
      omega)
    (fun a ha S' hS' C1 hC1 C2 hC2 hsub =>
      not_hasSum_of_isSumFree (isSumFree_subset (insert_subset_insert u hS') (hSa_sf a ha))
        (hasSum_mono (insert_subset_insert u hsub) (hcross C1 hC1 C2 hC2)))
    ((81 : ℝ) / 100) (by norm_num) (by norm_num) (fun T hT => by
      have hTne : T ≠ ∅ := (mem_erase.mp hT).1
      have hTH : T ⊆ H := mem_powerset.mp (mem_erase.mp hT).2
      rcases nonempty_iff_ne_empty.mpr hTne with ⟨x, hxT⟩
      have hxH : x ∈ H := hTH hxT
      have hxr := mem_Icc.mp (hHn hxH)
      have hxno := hu_no x hxH
      have hcnt := cond_sum_free_count n pr u x hpr_prime hpr_mod hpr_big
        hu1 hun hxr.1 hxr.2 hxno.1 hxno.2.1 hxno.2.2
      have hfilt_eq : A_u.filter (fun a => x ∈ Sa a) = A_all.filter (fun a => inS a u ∧ inS a x) := by
        ext a; simp only [A_u, mem_filter, Sa, hxH, true_and, and_assoc]
      have hsub : A_u.filter (fun a => T ∩ Sa a = ∅) ⊆ A_u.filter (fun a => x ∉ Sa a) := by
        intro a ha; rcases mem_filter.mp ha with ⟨haA, hTe⟩
        refine mem_filter.mpr ⟨haA, fun hxS => ?_⟩
        have : x ∈ T ∩ Sa a := mem_inter.mpr ⟨hxT, hxS⟩
        rw [hTe] at this; exact notMem_empty x this
      have hcompl := Finset.card_filter_add_card_filter_not (s := A_u) (fun a => x ∈ Sa a)
      have hle := card_le_card hsub
      rw [hfilt_eq] at hcompl
      have h81 : 100 * (A_u.filter (fun a => T ∩ Sa a = ∅)).card ≤ 81 * A_u.card := by
        change 19 * (m + 1) ≤ 100 * (A_all.filter (fun a => inS a u ∧ inS a x)).card at hcnt
        omega
      have h81r : (100 : ℝ) * ((A_u.filter (fun a => T ∩ Sa a = ∅)).card : ℝ) ≤ 81 * (A_u.card : ℝ) := by
        exact_mod_cast h81
      linarith)
  -- `hfb`: `(119/100)^2 * p*q ≤ (81/100)^2 * (1-p)*(1-q)`; since `81/119 ≤ 7/10`, `100*p*q ≤ 49*(1-p)*(1-q)`!
  dsimp only at hfb
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ H.card := by positivity
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) h2pos.le
  have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) h2pos.le
  have hp1 : p ≤ 1 := by
    rw [div_le_one h2pos]; have := card_le_card hF1; rw [card_powerset] at this; exact_mod_cast this
  have hq1 : q ≤ 1 := by
    rw [div_le_one h2pos]; have := card_le_card hF2; rw [card_powerset] at this; exact_mod_cast this
  nlinarith [mul_nonneg hp0 hq0, mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1)]

/-! ### Part 4: Algebraic bound on the 7-vertex graph of `A = {a, 2a, 4a, 8a}` -/

/-- 2-piece linear relaxation of `x + y + 3*x*y ≤ 1` at knot `1/3`. -/
private lemma g02_lin {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h : x + y + 3 * x * y ≤ 1) :
    (x ≤ 1 / 3 → 2 * x + y ≤ 1) ∧ (1 / 3 ≤ x → x + 2 * y ≤ 1) := by
  constructor
  · intro hx
    have h1 : (1 - 2 * x - y) * (1 + 3 * x) = (1 - x - y - 3 * x * y) + 2 * x * (1 - 3 * x) := by ring
    nlinarith
  · intro hx
    have h1 : (1 - x - 2 * y) * (1 + 3 * x) = 2 * (1 - x - y - 3 * x * y) + (1 - x) * (3 * x - 1) := by ring
    nlinarith

/-- 3-piece linear relaxation of `49*x + 49*y + 51*x*y ≤ 49` at knots `1/3` and `1/2`. -/
private lemma h6_lin {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h : 49 * x + 49 * y + 51 * x * y ≤ 49) :
    (x ≤ 1 / 3 → 3 * x + 2 * y ≤ 2) ∧
    (1 / 3 ≤ x → x ≤ 1 / 2 → 6 * x + 6 * y ≤ 5) ∧
    (1 / 2 ≤ x → 2 * x + 3 * y ≤ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    have h1 : (2 - 3 * x - 2 * y) * (49 + 51 * x) =
        2 * (49 - 49 * x - 49 * y - 51 * x * y) + x * (53 - 153 * x) := by ring
    nlinarith
  · intro hxlo hxhi
    have h1 : (5 - 6 * x - 6 * y) * (49 + 51 * x) =
        6 * (49 - 49 * x - 49 * y - 51 * x * y) + (306 * (x - 1 / 3) * (1 / 2 - x) + 2) := by ring
    nlinarith
  · intro hx
    have h1 : (2 - 2 * x - 3 * y) * (49 + 51 * x) =
        3 * (49 - 49 * x - 49 * y - 51 * x * y) + (1 - x) * (102 * x - 49) := by ring
    nlinarith

/-- For the 7 non-full valid subsets of `{a, 2a, 4a, 8a}`, the 12 complement bounds,
the edge `(0,2)` bound `p0 + p2 + 3*p0*p2 ≤ 1`, and the 6 singleton bounds
`49*p_i + 49*p_j + 51*p_i*p_j ≤ 49` imply `p0 + p1 + p2 + p3 + p4 + p5 + p6 ≤ 3`. -/
private lemma seven_vertex_bound {p0 p1 p2 p3 p4 p5 p6 : ℝ}
    (h0l : 0 ≤ p0) (h0u : p0 ≤ 1) (h1l : 0 ≤ p1) (h1u : p1 ≤ 1)
    (h2l : 0 ≤ p2) (h2u : p2 ≤ 1) (_h3l : 0 ≤ p3) (_h3u : p3 ≤ 1)
    (_h4l : 0 ≤ p4) (_h4u : p4 ≤ 1) (_h5l : 0 ≤ p5) (_h5u : p5 ≤ 1)
    (_h6l : 0 ≤ p6) (_h6u : p6 ≤ 1)
    (_c01 : p0 + p1 ≤ 1) (_c02 : p0 + p2 ≤ 1) (_c05 : p0 + p5 ≤ 1) (_c06 : p0 + p6 ≤ 1)
    (_c12 : p1 + p2 ≤ 1) (_c14 : p1 + p4 ≤ 1) (_c15 : p1 + p5 ≤ 1)
    (_c23 : p2 + p3 ≤ 1) (_c24 : p2 + p4 ≤ 1)
    (c35 : p3 + p5 ≤ 1) (c45 : p4 + p5 ≤ 1) (c46 : p4 + p6 ≤ 1)
    (e02 : p0 + p2 + 3 * p0 * p2 ≤ 1)
    (e01 : 49 * p0 + 49 * p1 + 51 * p0 * p1 ≤ 49)
    (e06 : 49 * p0 + 49 * p6 + 51 * p0 * p6 ≤ 49)
    (e14 : 49 * p1 + 49 * p4 + 51 * p1 * p4 ≤ 49)
    (e12 : 49 * p1 + 49 * p2 + 51 * p1 * p2 ≤ 49)
    (e15 : 49 * p1 + 49 * p5 + 51 * p1 * p5 ≤ 49)
    (e23 : 49 * p2 + 49 * p3 + 51 * p2 * p3 ≤ 49) :
    p0 + p1 + p2 + p3 + p4 + p5 + p6 ≤ 3 := by
  have g02 := g02_lin h0l h0u e02
  have g20 := g02_lin (y := p0) h2l h2u (by linarith)
  have h01 := h6_lin h0l h0u e01
  have h10 := h6_lin (y := p0) h1l h1u (by linarith)
  have h06 := h6_lin h0l h0u e06
  have h14 := h6_lin h1l h1u e14
  have h12 := h6_lin h1l h1u e12
  have h21 := h6_lin (y := p1) h2l h2u (by linarith)
  have h15 := h6_lin h1l h1u e15
  have h23 := h6_lin h2l h2u e23
  -- Split `p0, p1, p2` into `[0, 1/3]`, `[1/3, 1/2]`, `[1/2, 1]` (27 pure linear regions)!
  have tri : ∀ x : ℝ, x ≤ 1 / 3 ∨ (1 / 3 ≤ x ∧ x ≤ 1 / 2) ∨ 1 / 2 ≤ x := fun x => by
    by_cases h1 : x ≤ 1 / 3
    · exact Or.inl h1
    · by_cases h2 : x ≤ 1 / 2
      · exact Or.inr (Or.inl ⟨le_of_not_ge h1, h2⟩)
      · exact Or.inr (Or.inr (le_of_not_ge h2))
  rcases tri p0 with r0 | ⟨r0a, r0b⟩ | r0 <;>
    rcases tri p1 with r1 | ⟨r1a, r1b⟩ | r1 <;>
    rcases tri p2 with r2 | ⟨r2a, r2b⟩ | r2
  · have := g02.1 r0; have := g20.1 r2; have := h01.1 r0; have := h10.1 r1
    have := h06.1 r0; have := h14.1 r1; have := h12.1 r1; have := h21.1 r2
    have := h15.1 r1; have := h23.1 r2; linarith
  · have := g02.1 r0; have := g20.2 r2a; have := h01.1 r0; have := h10.1 r1
    have := h06.1 r0; have := h14.1 r1; have := h12.1 r1; have := h21.2.1 r2a r2b
    have := h15.1 r1; have := h23.2.1 r2a r2b; linarith
  · have := g02.1 r0; have := g20.2 (by linarith); have := h01.1 r0; have := h10.1 r1
    have := h06.1 r0; have := h14.1 r1; have := h12.1 r1; have := h21.2.2 r2
    have := h15.1 r1; have := h23.2.2 r2; linarith
  · have := g02.1 r0; have := g20.1 r2; have := h01.1 r0; have := h10.2.1 r1a r1b
    have := h06.1 r0; have := h14.2.1 r1a r1b; have := h12.2.1 r1a r1b; have := h21.1 r2
    have := h15.2.1 r1a r1b; have := h23.1 r2; linarith
  · have := g02.1 r0; have := g20.2 r2a; have := h01.1 r0; have := h10.2.1 r1a r1b
    have := h06.1 r0; have := h14.2.1 r1a r1b; have := h12.2.1 r1a r1b; have := h21.2.1 r2a r2b
    have := h15.2.1 r1a r1b; have := h23.2.1 r2a r2b; linarith
  · have := g02.1 r0; have := g20.2 (by linarith); have := h01.1 r0; have := h10.2.1 r1a r1b
    have := h06.1 r0; have := h14.2.1 r1a r1b; have := h12.2.1 r1a r1b; have := h21.2.2 r2
    have := h15.2.1 r1a r1b; have := h23.2.2 r2; linarith
  · have := g02.1 r0; have := g20.1 r2; have := h01.1 r0; have := h10.2.2 r1
    have := h06.1 r0; have := h14.2.2 r1; have := h12.2.2 r1; have := h21.1 r2
    have := h15.2.2 r1; have := h23.1 r2; linarith
  · have := g02.1 r0; have := g20.2 r2a; have := h01.1 r0; have := h10.2.2 r1
    have := h06.1 r0; have := h14.2.2 r1; have := h12.2.2 r1; have := h21.2.1 r2a r2b
    have := h15.2.2 r1; have := h23.2.1 r2a r2b; linarith
  · have := g02.1 r0; have := g20.2 (by linarith); have := h01.1 r0; have := h10.2.2 r1
    have := h06.1 r0; have := h14.2.2 r1; have := h12.2.2 r1; have := h21.2.2 r2
    have := h15.2.2 r1; have := h23.2.2 r2; linarith
  · have := g02.2 r0a; have := g20.1 r2; have := h01.2.1 r0a r0b; have := h10.1 r1
    have := h06.2.1 r0a r0b; have := h14.1 r1; have := h12.1 r1; have := h21.1 r2
    have := h15.1 r1; have := h23.1 r2; linarith
  · have := g02.2 r0a; have := g20.2 r2a; have := h01.2.1 r0a r0b; have := h10.1 r1
    have := h06.2.1 r0a r0b; have := h14.1 r1; have := h12.1 r1; have := h21.2.1 r2a r2b
    have := h15.1 r1; have := h23.2.1 r2a r2b; linarith
  · have := g02.2 r0a; have := g20.2 (by linarith); have := h01.2.1 r0a r0b; have := h10.1 r1
    have := h06.2.1 r0a r0b; have := h14.1 r1; have := h12.1 r1; have := h21.2.2 r2
    have := h15.1 r1; have := h23.2.2 r2; linarith
  · have := g02.2 r0a; have := g20.1 r2; have := h01.2.1 r0a r0b; have := h10.2.1 r1a r1b
    have := h06.2.1 r0a r0b; have := h14.2.1 r1a r1b; have := h12.2.1 r1a r1b; have := h21.1 r2
    have := h15.2.1 r1a r1b; have := h23.1 r2; linarith
  · have := g02.2 r0a; have := g20.2 r2a; have := h01.2.1 r0a r0b; have := h10.2.1 r1a r1b
    have := h06.2.1 r0a r0b; have := h14.2.1 r1a r1b; have := h12.2.1 r1a r1b; have := h21.2.1 r2a r2b
    have := h15.2.1 r1a r1b; have := h23.2.1 r2a r2b; linarith
  · have := g02.2 r0a; have := g20.2 (by linarith); have := h01.2.1 r0a r0b; have := h10.2.1 r1a r1b
    have := h06.2.1 r0a r0b; have := h14.2.1 r1a r1b; have := h12.2.1 r1a r1b; have := h21.2.2 r2
    have := h15.2.1 r1a r1b; have := h23.2.2 r2; linarith
  · have := g02.2 r0a; have := g20.1 r2; have := h01.2.1 r0a r0b; have := h10.2.2 r1
    have := h06.2.1 r0a r0b; have := h14.2.2 r1; have := h12.2.2 r1; have := h21.1 r2
    have := h15.2.2 r1; have := h23.1 r2; linarith
  · have := g02.2 r0a; have := g20.2 r2a; have := h01.2.1 r0a r0b; have := h10.2.2 r1
    have := h06.2.1 r0a r0b; have := h14.2.2 r1; have := h12.2.2 r1; have := h21.2.1 r2a r2b
    have := h15.2.2 r1; have := h23.2.1 r2a r2b; linarith
  · have := g02.2 r0a; have := g20.2 (by linarith); have := h01.2.1 r0a r0b; have := h10.2.2 r1
    have := h06.2.1 r0a r0b; have := h14.2.2 r1; have := h12.2.2 r1; have := h21.2.2 r2
    have := h15.2.2 r1; have := h23.2.2 r2; linarith
  · have := g02.2 (by linarith); have := g20.1 r2; have := h01.2.2 r0; have := h10.1 r1
    have := h06.2.2 r0; have := h14.1 r1; have := h12.1 r1; have := h21.1 r2
    have := h15.1 r1; have := h23.1 r2; linarith
  · have := g02.2 (by linarith); have := g20.2 r2a; have := h01.2.2 r0; have := h10.1 r1
    have := h06.2.2 r0; have := h14.1 r1; have := h12.1 r1; have := h21.2.1 r2a r2b
    have := h15.1 r1; have := h23.2.1 r2a r2b; linarith
  · have := g02.2 (by linarith); have := g20.2 (by linarith); have := h01.2.2 r0; have := h10.1 r1
    have := h06.2.2 r0; have := h14.1 r1; have := h12.1 r1; have := h21.2.2 r2
    have := h15.1 r1; have := h23.2.2 r2; linarith
  · have := g02.2 (by linarith); have := g20.1 r2; have := h01.2.2 r0; have := h10.2.1 r1a r1b
    have := h06.2.2 r0; have := h14.2.1 r1a r1b; have := h12.2.1 r1a r1b; have := h21.1 r2
    have := h15.2.1 r1a r1b; have := h23.1 r2; linarith
  · have := g02.2 (by linarith); have := g20.2 r2a; have := h01.2.2 r0; have := h10.2.1 r1a r1b
    have := h06.2.2 r0; have := h14.2.1 r1a r1b; have := h12.2.1 r1a r1b; have := h21.2.1 r2a r2b
    have := h15.2.1 r1a r1b; have := h23.2.1 r2a r2b; linarith
  · have := g02.2 (by linarith); have := g20.2 (by linarith); have := h01.2.2 r0; have := h10.2.1 r1a r1b
    have := h06.2.2 r0; have := h14.2.1 r1a r1b; have := h12.2.1 r1a r1b; have := h21.2.2 r2
    have := h15.2.1 r1a r1b; have := h23.2.2 r2; linarith
  · have := g02.2 (by linarith); have := g20.1 r2; have := h01.2.2 r0; have := h10.2.2 r1
    have := h06.2.2 r0; have := h14.2.2 r1; have := h12.2.2 r1; have := h21.1 r2
    have := h15.2.2 r1; have := h23.1 r2; linarith
  · have := g02.2 (by linarith); have := g20.2 r2a; have := h01.2.2 r0; have := h10.2.2 r1
    have := h06.2.2 r0; have := h14.2.2 r1; have := h12.2.2 r1; have := h21.2.1 r2a r2b
    have := h15.2.2 r1; have := h23.2.1 r2a r2b; linarith
  · have := g02.2 (by linarith); have := g20.2 (by linarith); have := h01.2.2 r0; have := h10.2.2 r1
    have := h06.2.2 r0; have := h14.2.2 r1; have := h12.2.2 r1; have := h21.2.2 r2
    have := h15.2.2 r1; have := h23.2.2 r2; linarith

/-! ### Part 5: Putting Case 1 and Case 2 together -/

private lemma card_eq_four_sorted {A : Finset ℕ} (hA : A.card = 4) :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ A = {a, b, c, d} := by
  have hne0 : A.Nonempty := card_pos.mp (by omega)
  let a := A.min' hne0
  have ha : a ∈ A := min'_mem A hne0
  let A1 := A.erase a
  have hA1 : A1.card = 3 := by rw [card_erase_of_mem ha, hA]
  have hne1 : A1.Nonempty := card_pos.mp (by omega)
  let b := A1.min' hne1
  have hb1 : b ∈ A1 := min'_mem A1 hne1
  have hab : a < b := lt_of_le_of_ne (min'_le A b (mem_of_mem_erase hb1)) (Ne.symm (ne_of_mem_erase hb1))
  let A2 := A1.erase b
  have hA2 : A2.card = 2 := by rw [card_erase_of_mem hb1, hA1]
  have hne2 : A2.Nonempty := card_pos.mp (by omega)
  let c := A2.min' hne2
  have hc2 : c ∈ A2 := min'_mem A2 hne2
  have hbc : b < c := lt_of_le_of_ne (min'_le A1 c (mem_of_mem_erase hc2)) (Ne.symm (ne_of_mem_erase hc2))
  let A3 := A2.erase c
  have hA3 : A3.card = 1 := by rw [card_erase_of_mem hc2, hA2]
  rcases card_eq_one.mp hA3 with ⟨d, hd3⟩
  have hd2 : d ∈ A2 := mem_of_mem_erase (hd3 ▸ mem_singleton_self d)
  have hcd : c < d := lt_of_le_of_ne (min'_le A2 d hd2) (Ne.symm (ne_of_mem_erase (hd3 ▸ mem_singleton_self d)))
  refine ⟨a, b, c, d, hab, hbc, hcd, ?_⟩
  ext x
  have h1 : x ∈ A ↔ x = a ∨ x ∈ A1 := by
    by_cases hxa : x = a
    · subst hxa; simp [ha]
    · simp [A1, hxa]
  have h2 : x ∈ A1 ↔ x = b ∨ x ∈ A2 := by
    by_cases hxb : x = b
    · subst hxb; simp [hb1]
    · simp [A2, hxb]
  have h3 : x ∈ A2 ↔ x = c ∨ x ∈ A3 := by
    by_cases hxc : x = c
    · subst hxc; simp [hc2]
    · simp [A3, hxc]
  simp only [h1, h2, h3, hd3, mem_singleton, mem_insert]

private lemma hasSum_of_pos_card_ge_two {S : Finset ℕ} (hpos : ∀ x ∈ S, 0 < x)
    (hS : HasSum S) : 2 ≤ S.card := by
  rcases hS with ⟨x, hx, y, hy, z, hz, hxyz⟩
  have hne : x ≠ z := by have := hpos y hy; omega
  have hsub : ({x, z} : Finset ℕ) ⊆ S := by
    intro u hu; rcases mem_insert.mp hu with rfl | hu'
    · exact hx
    · exact mem_singleton.mp hu' ▸ hz
  calc 2 = ({x, z} : Finset ℕ).card := (card_pair hne).symm
    _ ≤ S.card := card_le_card hsub

private lemma hasSum_pair_iff {x y : ℕ} (hx : 0 < x) (hxy : x < y) :
    HasSum ({x, y} : Finset ℕ) ↔ y = 2 * x := by
  constructor
  · rintro ⟨u, hu, v, hv, w, hw, huvw⟩
    simp only [mem_insert, mem_singleton] at hu hv hw
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> omega
  · intro h
    exact ⟨x, by simp, x, by simp, y, by simp, by omega⟩

private lemma valid_sub_geom {a b c d : ℕ} (ha_pos : 0 < a) (hb_eq : b = 2 * a)
    (hc_eq : c = 4 * a) (hd_eq : d = 8 * a) (S : Finset ℕ)
    (hSA : S ⊆ ({a, b, c, d} : Finset ℕ)) (hShs : HasSum S) :
    S ∈ ({({a, b} : Finset ℕ), {b, c}, {c, d}, {a, b, c}, {a, b, d}, {a, c, d}, {b, c, d}, {a, b, c, d}} : Finset (Finset ℕ)) := by
  have hA4_card : ({a, b, c, d} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
    simp <;> omega
  have hA_pos : ∀ x ∈ ({a, b, c, d} : Finset ℕ), 0 < x := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hS2 : 2 ≤ S.card := hasSum_of_pos_card_ge_two (fun x hx => hA_pos x (hSA hx)) hShs
  have hS4 : S.card ≤ 4 := (card_le_card hSA).trans hA4_card.le
  by_cases h4 : S.card = 4
  · have hSe : S = {a, b, c, d} := eq_of_subset_of_card_le hSA (by omega)
    simp [hSe]
  · by_cases h3 : S.card = 3
    · have hdiff_pos : 0 < (({a, b, c, d} : Finset ℕ) \ S).card := by
        have := card_sdiff_add_card_eq_card hSA; omega
      rcases card_pos.mp hdiff_pos with ⟨u, hu⟩
      have huA : u ∈ ({a, b, c, d} : Finset ℕ) := (mem_sdiff.mp hu).1
      have huS : u ∉ S := (mem_sdiff.mp hu).2
      have hSe : S = ({a, b, c, d} : Finset ℕ).erase u := by
        apply eq_of_subset_of_card_le
        · intro x hx; exact mem_erase.mpr ⟨fun hxu => huS (hxu ▸ hx), hSA hx⟩
        · rw [card_erase_of_mem huA, hA4_card, h3]
      rw [hSe]
      simp only [mem_insert, mem_singleton] at huA
      rcases huA with h | h | h | h
      · rw [h]
        have : ({a, b, c, d} : Finset ℕ).erase a = {b, c, d} := by
          ext x; simp only [mem_erase, mem_insert, mem_singleton]; omega
        rw [this]; simp
      · rw [h]
        have : ({a, b, c, d} : Finset ℕ).erase b = {a, c, d} := by
          ext x; simp only [mem_erase, mem_insert, mem_singleton]; omega
        rw [this]; simp
      · rw [h]
        have : ({a, b, c, d} : Finset ℕ).erase c = {a, b, d} := by
          ext x; simp only [mem_erase, mem_insert, mem_singleton]; omega
        rw [this]; simp
      · rw [h]
        have : ({a, b, c, d} : Finset ℕ).erase d = {a, b, c} := by
          ext x; simp only [mem_erase, mem_insert, mem_singleton]; omega
        rw [this]; simp
    · have hS2eq : S.card = 2 := by omega
      rcases card_eq_two.mp hS2eq with ⟨x, y, hxy, rfl⟩
      have hxA : x ∈ ({a, b, c, d} : Finset ℕ) := hSA (by simp)
      have hyA : y ∈ ({a, b, c, d} : Finset ℕ) := hSA (by simp)
      rcases hShs with ⟨u, hu, v, hv, w, hw, huvw⟩
      simp only [mem_insert, mem_singleton] at hu hv hw hxA hyA
      rcases hxA with rfl | rfl | rfl | rfl <;> rcases hyA with rfl | rfl | rfl | rfl <;>
        try (exact absurd rfl hxy)
      all_goals
        first
        | (simp [pair_comm]; done)
        | (exfalso; rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
            rcases hw with rfl | rfl <;> omega)

private lemma case2_fiber_sum (n : ℕ) (F : Finset (Finset ℕ)) (hF : ∀ B ∈ F, B ⊆ Icc 1 n)
    (hI : SumIntersecting F) {a b c d : ℕ}
    (ha_pos : 0 < a) (hb_eq : b = 2 * a) (hc_eq : c = 4 * a) (hd_eq : d = 8 * a)
    (hAF : ({a, b, c, d} : Finset ℕ) ∈ F) :
    let A4 : Finset ℕ := {a, b, c, d}
    let H : Finset ℕ := (Icc 1 n) \ A4
    let Fib (S : Finset ℕ) : Finset (Finset ℕ) := H.powerset.filter (fun C => S ∪ C ∈ F)
    F.card ≤ (Fib {a, b}).card + (Fib {b, c}).card + (Fib {c, d}).card + (Fib {a, b, c}).card +
      (Fib {a, b, d}).card + (Fib {a, c, d}).card + (Fib {b, c, d}).card + (Fib {a, b, c, d}).card := by
  intro A4 H Fib
  let S0 : Finset ℕ := {a, b}
  let S1 : Finset ℕ := {b, c}
  let S2 : Finset ℕ := {c, d}
  let S3 : Finset ℕ := {a, b, c}
  let S4 : Finset ℕ := {a, b, d}
  let S5 : Finset ℕ := {a, c, d}
  let S6 : Finset ℕ := {b, c, d}
  let S7 : Finset ℕ := {a, b, c, d}
  have hF_sub : F ⊆ (Fib S0).image (S0 ∪ ·) ∪ ((Fib S1).image (S1 ∪ ·) ∪
      ((Fib S2).image (S2 ∪ ·) ∪ ((Fib S3).image (S3 ∪ ·) ∪
      ((Fib S4).image (S4 ∪ ·) ∪ ((Fib S5).image (S5 ∪ ·) ∪
      ((Fib S6).image (S6 ∪ ·) ∪ (Fib S7).image (S7 ∪ ·))))))) := by
    intro B hB
    have hBA : B ∩ A4 ∈ ({S0, S1, S2, S3, S4, S5, S6, S7} : Finset (Finset ℕ)) :=
      valid_sub_geom ha_pos hb_eq hc_eq hd_eq (B ∩ A4) inter_subset_right (hI B hB A4 hAF)
    have hBeq : B = (B ∩ A4) ∪ (B \ A4) := by
      ext x; simp only [mem_union, mem_inter, mem_sdiff]
      constructor
      · intro hx; by_cases hxA : x ∈ A4
        · exact Or.inl ⟨hx, hxA⟩
        · exact Or.inr ⟨hx, hxA⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hBdiff : B \ A4 ∈ H.powerset := mem_powerset.mpr (sdiff_subset_sdiff (hF B hB) Subset.rfl)
    have hmem : ∀ S, B ∩ A4 = S → B ∈ (Fib S).image (S ∪ ·) := fun S hS =>
      mem_image.mpr ⟨B \ A4, mem_filter.mpr ⟨hBdiff, by rw [← hS, ← hBeq]; exact hB⟩, by rw [← hS, ← hBeq]⟩
    simp only [mem_insert, mem_singleton] at hBA
    simp only [mem_union]
    rcases hBA with h | h | h | h | h | h | h | h
    · exact Or.inl (hmem S0 h)
    · exact Or.inr (Or.inl (hmem S1 h))
    · exact Or.inr (Or.inr (Or.inl (hmem S2 h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hmem S3 h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmem S4 h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmem S5 h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hmem S6 h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmem S7 h)))))))
  have h0 := card_le_card hF_sub
  have h1 := card_union_le ((Fib S0).image (S0 ∪ ·))
    ((Fib S1).image (S1 ∪ ·) ∪ ((Fib S2).image (S2 ∪ ·) ∪ ((Fib S3).image (S3 ∪ ·) ∪
    ((Fib S4).image (S4 ∪ ·) ∪ ((Fib S5).image (S5 ∪ ·) ∪ ((Fib S6).image (S6 ∪ ·) ∪ (Fib S7).image (S7 ∪ ·)))))))
  have h2 := card_union_le ((Fib S1).image (S1 ∪ ·))
    ((Fib S2).image (S2 ∪ ·) ∪ ((Fib S3).image (S3 ∪ ·) ∪ ((Fib S4).image (S4 ∪ ·) ∪
    ((Fib S5).image (S5 ∪ ·) ∪ ((Fib S6).image (S6 ∪ ·) ∪ (Fib S7).image (S7 ∪ ·))))))
  have h3 := card_union_le ((Fib S2).image (S2 ∪ ·))
    ((Fib S3).image (S3 ∪ ·) ∪ ((Fib S4).image (S4 ∪ ·) ∪
    ((Fib S5).image (S5 ∪ ·) ∪ ((Fib S6).image (S6 ∪ ·) ∪ (Fib S7).image (S7 ∪ ·)))))
  have h4 := card_union_le ((Fib S3).image (S3 ∪ ·))
    ((Fib S4).image (S4 ∪ ·) ∪ ((Fib S5).image (S5 ∪ ·) ∪ ((Fib S6).image (S6 ∪ ·) ∪ (Fib S7).image (S7 ∪ ·))))
  have h5 := card_union_le ((Fib S4).image (S4 ∪ ·))
    ((Fib S5).image (S5 ∪ ·) ∪ ((Fib S6).image (S6 ∪ ·) ∪ (Fib S7).image (S7 ∪ ·)))
  have h6 := card_union_le ((Fib S5).image (S5 ∪ ·))
    ((Fib S6).image (S6 ∪ ·) ∪ (Fib S7).image (S7 ∪ ·))
  have h7 := card_union_le ((Fib S6).image (S6 ∪ ·)) ((Fib S7).image (S7 ∪ ·))
  have hi0 : ((Fib S0).image (S0 ∪ ·)).card ≤ (Fib S0).card := card_image_le
  have hi1 : ((Fib S1).image (S1 ∪ ·)).card ≤ (Fib S1).card := card_image_le
  have hi2 : ((Fib S2).image (S2 ∪ ·)).card ≤ (Fib S2).card := card_image_le
  have hi3 : ((Fib S3).image (S3 ∪ ·)).card ≤ (Fib S3).card := card_image_le
  have hi4 : ((Fib S4).image (S4 ∪ ·)).card ≤ (Fib S4).card := card_image_le
  have hi5 : ((Fib S5).image (S5 ∪ ·)).card ≤ (Fib S5).card := card_image_le
  have hi6 : ((Fib S6).image (S6 ∪ ·)).card ≤ (Fib S6).card := card_image_le
  have hi7 : ((Fib S7).image (S7 ∪ ·)).card ≤ (Fib S7).card := card_image_le
  change F.card ≤ (Fib S0).card + (Fib S1).card + (Fib S2).card + (Fib S3).card +
      (Fib S4).card + (Fib S5).card + (Fib S6).card + (Fib S7).card
  omega

private lemma case2_proof (n : ℕ) (F : Finset (Finset ℕ)) (hF : ∀ B ∈ F, B ⊆ Icc 1 n)
    (hI : SumIntersecting F) {a b c d : ℕ}
    (ha_pos : 0 < a) (hd_le : d ≤ n)
    (hb_eq : b = 2 * a) (hc_eq : c = 4 * a) (hd_eq : d = 8 * a)
    (hAF : ({a, b, c, d} : Finset ℕ) ∈ F) (hAcard : ({a, b, c, d} : Finset ℕ).card = 4) :
    4 * F.card ≤ 2 ^ n := by
  let A4 : Finset ℕ := {a, b, c, d}
  have hAn : A4 ⊆ Icc 1 n := hF A4 hAF
  let H : Finset ℕ := (Icc 1 n) \ A4
  have hH_card : H.card + 4 = n := by
    have h1 := card_sdiff_add_card_eq_card hAn
    dsimp only [H, A4] at h1 ⊢
    rw [Nat.card_Icc, hAcard] at h1
    omega
  have hpow : 2 ^ n = 16 * 2 ^ H.card := by
    have : n = 4 + H.card := by omega
    rw [this, pow_add]; norm_num
  have hdisj_AH : Disjoint A4 H := disjoint_sdiff
  let S0 : Finset ℕ := {a, b}
  let S1 : Finset ℕ := {b, c}
  let S2 : Finset ℕ := {c, d}
  let S3 : Finset ℕ := {a, b, c}
  let S4 : Finset ℕ := {a, b, d}
  let S5 : Finset ℕ := {a, c, d}
  let S6 : Finset ℕ := {b, c, d}
  let S7 : Finset ℕ := {a, b, c, d}
  let Fib (S : Finset ℕ) : Finset (Finset ℕ) := H.powerset.filter (fun C => S ∪ C ∈ F)
  have hFib_sub : ∀ S, Fib S ⊆ H.powerset := fun S => filter_subset _ _
  have hF_le_sum : F.card ≤ (Fib S0).card + (Fib S1).card + (Fib S2).card + (Fib S3).card +
      (Fib S4).card + (Fib S5).card + (Fib S6).card + (Fib S7).card :=
    case2_fiber_sum n F hF hI ha_pos hb_eq hc_eq hd_eq hAF
  -- Helpers for fiber intersections:
  have hinter_union : ∀ (S U C1 C2 : Finset ℕ), S ⊆ A4 → U ⊆ A4 → C1 ⊆ H → C2 ⊆ H →
      (S ∪ C1) ∩ (U ∪ C2) = (S ∩ U) ∪ (C1 ∩ C2) := by
    intro S U C1 C2 hSA hUA hC1H hC2H
    ext w; simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hwS | hwC1, hwU | hwC2⟩
      · exact Or.inl ⟨hwS, hwU⟩
      · exfalso; exact disjoint_left.mp hdisj_AH (hSA hwS) (hC2H hwC2)
      · exfalso; exact disjoint_left.mp hdisj_AH (hUA hwU) (hC1H hwC1)
      · exact Or.inr ⟨hwC1, hwC2⟩
    · rintro (⟨hwS, hwU⟩ | ⟨hwC1, hwC2⟩)
      · exact ⟨Or.inl hwS, Or.inl hwU⟩
      · exact ⟨Or.inr hwC1, Or.inr hwC2⟩
  have hcompl_of_no_sum : ∀ S U : Finset ℕ, S ⊆ A4 → U ⊆ A4 → ¬ HasSum (S ∩ U) →
      (Fib S).card / (2 : ℝ) ^ H.card + (Fib U).card / (2 : ℝ) ^ H.card ≤ 1 := by
    intro S U hSA hUA hno
    exact complement_density_bound H (Fib S) (Fib U) (hFib_sub S) (hFib_sub U) (fun C1 hC1 C2 hC2 hempty => by
      have hhs := hI (S ∪ C1) (mem_filter.mp hC1).2 (U ∪ C2) (mem_filter.mp hC2).2
      rw [hinter_union S U C1 C2 hSA hUA (mem_powerset.mp (mem_filter.mp hC1).1)
          (mem_powerset.mp (mem_filter.mp hC2).1), hempty, union_empty] at hhs
      exact hno hhs)
  -- Verify the 12 intersections `S_i ∩ S_j` explicitly!
  have hS01 : S0 ∩ S1 = {b} := by ext x; simp only [S0, S1, mem_inter, mem_insert, mem_singleton]; omega
  have hS02 : S0 ∩ S2 = ∅ := by ext x; simp only [S0, S2, mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]; omega
  have hS05 : S0 ∩ S5 = {a} := by ext x; simp only [S0, S5, mem_inter, mem_insert, mem_singleton]; omega
  have hS06 : S0 ∩ S6 = {b} := by ext x; simp only [S0, S6, mem_inter, mem_insert, mem_singleton]; omega
  have hS12 : S1 ∩ S2 = {c} := by ext x; simp only [S1, S2, mem_inter, mem_insert, mem_singleton]; omega
  have hS14 : S1 ∩ S4 = {b} := by ext x; simp only [S1, S4, mem_inter, mem_insert, mem_singleton]; omega
  have hS15 : S1 ∩ S5 = {c} := by ext x; simp only [S1, S5, mem_inter, mem_insert, mem_singleton]; omega
  have hS23 : S2 ∩ S3 = {c} := by ext x; simp only [S2, S3, mem_inter, mem_insert, mem_singleton]; omega
  have hS24 : S2 ∩ S4 = {d} := by ext x; simp only [S2, S4, mem_inter, mem_insert, mem_singleton]; omega
  have hS35 : S3 ∩ S5 = {a, c} := by ext x; simp only [S3, S5, mem_inter, mem_insert, mem_singleton]; omega
  have hS45 : S4 ∩ S5 = {a, d} := by ext x; simp only [S4, S5, mem_inter, mem_insert, mem_singleton]; omega
  have hS46 : S4 ∩ S6 = {b, d} := by ext x; simp only [S4, S6, mem_inter, mem_insert, mem_singleton]; omega
  have hno_sing : ∀ u : ℕ, 0 < u → ¬ HasSum ({u} : Finset ℕ) := by
    rintro u hu ⟨x, hx, y, hy, z, hz, hxyz⟩
    simp only [mem_singleton] at hx hy hz; omega
  have hno_empty : ¬ HasSum (∅ : Finset ℕ) := by rintro ⟨x, hx, _⟩; exact notMem_empty x hx
  have hno_ac : ¬ HasSum ({a, c} : Finset ℕ) := by rw [hasSum_pair_iff ha_pos (by omega)]; omega
  have hno_ad : ¬ HasSum ({a, d} : Finset ℕ) := by rw [hasSum_pair_iff ha_pos (by omega)]; omega
  have hno_bd : ¬ HasSum ({b, d} : Finset ℕ) := by rw [hasSum_pair_iff (by omega) (by omega)]; omega
  have hb_no : ∀ x ∈ H, x ≠ b ∧ x ≠ 2 * b ∧ b ≠ 2 * x := by
    intro x hx
    have hnotA : x ∉ A4 := (mem_sdiff.mp hx).2
    refine ⟨?_, ?_, ?_⟩ <;> (intro h; apply hnotA; simp only [A4, mem_insert, mem_singleton]; omega)
  have hc_no : ∀ x ∈ H, x ≠ c ∧ x ≠ 2 * c ∧ c ≠ 2 * x := by
    intro x hx
    have hnotA : x ∉ A4 := (mem_sdiff.mp hx).2
    refine ⟨?_, ?_, ?_⟩ <;> (intro h; apply hnotA; simp only [A4, mem_insert, mem_singleton]; omega)
  have hsing_edge : ∀ (S U : Finset ℕ) (u : ℕ), S ⊆ A4 → U ⊆ A4 → S ∩ U = {u} →
      1 ≤ u → u ≤ n → (∀ x ∈ H, x ≠ u ∧ x ≠ 2 * u ∧ u ≠ 2 * x) →
      49 * ((Fib S).card / (2 : ℝ) ^ H.card) + 49 * ((Fib U).card / (2 : ℝ) ^ H.card) +
      51 * ((Fib S).card / (2 : ℝ) ^ H.card) * ((Fib U).card / (2 : ℝ) ^ H.card) ≤ 49 := by
    intro S U u hSA hUA hSU hu1 hun huno
    exact edge_singleton_bound n u H sdiff_subset hu1 hun huno (Fib S) (Fib U) (hFib_sub S) (hFib_sub U)
      (fun C1 hC1 C2 hC2 => by
        have hhs := hI (S ∪ C1) (mem_filter.mp hC1).2 (U ∪ C2) (mem_filter.mp hC2).2
        rw [hinter_union S U C1 C2 hSA hUA (mem_powerset.mp (mem_filter.mp hC1).1)
            (mem_powerset.mp (mem_filter.mp hC2).1), hSU, singleton_union] at hhs
        exact hhs)
  have hS0A : S0 ⊆ A4 := by intro x hx; simp only [S0, A4, mem_insert, mem_singleton] at hx ⊢; omega
  have hS1A : S1 ⊆ A4 := by intro x hx; simp only [S1, A4, mem_insert, mem_singleton] at hx ⊢; omega
  have hS2A : S2 ⊆ A4 := by intro x hx; simp only [S2, A4, mem_insert, mem_singleton] at hx ⊢; omega
  have hS3A : S3 ⊆ A4 := by intro x hx; simp only [S3, A4, mem_insert, mem_singleton] at hx ⊢; omega
  have hS4A : S4 ⊆ A4 := by intro x hx; simp only [S4, A4, mem_insert, mem_singleton] at hx ⊢; omega
  have hS5A : S5 ⊆ A4 := by intro x hx; simp only [S5, A4, mem_insert, mem_singleton] at hx ⊢; omega
  have hS6A : S6 ⊆ A4 := by intro x hx; simp only [S6, A4, mem_insert, mem_singleton] at hx ⊢; omega
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ H.card := by positivity
  let p0 := ((Fib S0).card : ℝ) / (2 : ℝ) ^ H.card
  let p1 := ((Fib S1).card : ℝ) / (2 : ℝ) ^ H.card
  let p2 := ((Fib S2).card : ℝ) / (2 : ℝ) ^ H.card
  let p3 := ((Fib S3).card : ℝ) / (2 : ℝ) ^ H.card
  let p4 := ((Fib S4).card : ℝ) / (2 : ℝ) ^ H.card
  let p5 := ((Fib S5).card : ℝ) / (2 : ℝ) ^ H.card
  let p6 := ((Fib S6).card : ℝ) / (2 : ℝ) ^ H.card
  let p7 := ((Fib S7).card : ℝ) / (2 : ℝ) ^ H.card
  have hle1 : ∀ S, ((Fib S).card : ℝ) / (2 : ℝ) ^ H.card ≤ 1 := fun S => by
    rw [div_le_one h2pos]; have := card_le_card (hFib_sub S); rw [card_powerset] at this; exact_mod_cast this
  have hnn : ∀ S, 0 ≤ ((Fib S).card : ℝ) / (2 : ℝ) ^ H.card := fun S =>
    div_nonneg (Nat.cast_nonneg _) h2pos.le
  have he02 : p0 + p2 + 3 * p0 * p2 ≤ 1 :=
    edge02_bound n H sdiff_subset (Fib S0) (Fib S2) (hFib_sub S0) (hFib_sub S2)
      (fun C1 hC1 C2 hC2 => by
        have hhs := hI (S0 ∪ C1) (mem_filter.mp hC1).2 (S2 ∪ C2) (mem_filter.mp hC2).2
        rw [hinter_union S0 S2 C1 C2 hS0A hS2A (mem_powerset.mp (mem_filter.mp hC1).1)
            (mem_powerset.mp (mem_filter.mp hC2).1), hS02, empty_union] at hhs
        exact hhs)
  have hsum7 : p0 + p1 + p2 + p3 + p4 + p5 + p6 ≤ 3 :=
    seven_vertex_bound (hnn S0) (hle1 S0) (hnn S1) (hle1 S1) (hnn S2) (hle1 S2)
      (hnn S3) (hle1 S3) (hnn S4) (hle1 S4) (hnn S5) (hle1 S5) (hnn S6) (hle1 S6)
      (hcompl_of_no_sum S0 S1 hS0A hS1A (hS01 ▸ hno_sing b (by omega)))
      (hcompl_of_no_sum S0 S2 hS0A hS2A (hS02 ▸ hno_empty))
      (hcompl_of_no_sum S0 S5 hS0A hS5A (hS05 ▸ hno_sing a ha_pos))
      (hcompl_of_no_sum S0 S6 hS0A hS6A (hS06 ▸ hno_sing b (by omega)))
      (hcompl_of_no_sum S1 S2 hS1A hS2A (hS12 ▸ hno_sing c (by omega)))
      (hcompl_of_no_sum S1 S4 hS1A hS4A (hS14 ▸ hno_sing b (by omega)))
      (hcompl_of_no_sum S1 S5 hS1A hS5A (hS15 ▸ hno_sing c (by omega)))
      (hcompl_of_no_sum S2 S3 hS2A hS3A (hS23 ▸ hno_sing c (by omega)))
      (hcompl_of_no_sum S2 S4 hS2A hS4A (hS24 ▸ hno_sing d (by omega)))
      (hcompl_of_no_sum S3 S5 hS3A hS5A (hS35 ▸ hno_ac))
      (hcompl_of_no_sum S4 S5 hS4A hS5A (hS45 ▸ hno_ad))
      (hcompl_of_no_sum S4 S6 hS4A hS6A (hS46 ▸ hno_bd))
      he02
      (hsing_edge S0 S1 b hS0A hS1A hS01 (by omega) (by omega) hb_no)
      (hsing_edge S0 S6 b hS0A hS6A hS06 (by omega) (by omega) hb_no)
      (hsing_edge S1 S4 b hS1A hS4A hS14 (by omega) (by omega) hb_no)
      (hsing_edge S1 S2 c hS1A hS2A hS12 (by omega) (by omega) hc_no)
      (hsing_edge S1 S5 c hS1A hS5A hS15 (by omega) (by omega) hc_no)
      (hsing_edge S2 S3 c hS2A hS3A hS23 (by omega) (by omega) hc_no)
  have hsum8 : p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 ≤ 4 := by
    have := hle1 S7; linarith
  have hreal : (F.card : ℝ) ≤ 4 * (2 : ℝ) ^ H.card := by
    have hFr : (F.card : ℝ) ≤ ((Fib S0).card + (Fib S1).card + (Fib S2).card + (Fib S3).card +
        (Fib S4).card + (Fib S5).card + (Fib S6).card + (Fib S7).card : ℝ) := by
      exact_mod_cast hF_le_sum
    have hmul := (mul_le_mul_of_nonneg_right hsum8 h2pos.le)
    dsimp only [p0, p1, p2, p3, p4, p5, p6, p7] at hmul
    have hclear : (((Fib S0).card : ℝ) / (2 : ℝ) ^ H.card + ((Fib S1).card : ℝ) / (2 : ℝ) ^ H.card +
        ((Fib S2).card : ℝ) / (2 : ℝ) ^ H.card + ((Fib S3).card : ℝ) / (2 : ℝ) ^ H.card +
        ((Fib S4).card : ℝ) / (2 : ℝ) ^ H.card + ((Fib S5).card : ℝ) / (2 : ℝ) ^ H.card +
        ((Fib S6).card : ℝ) / (2 : ℝ) ^ H.card + ((Fib S7).card : ℝ) / (2 : ℝ) ^ H.card) *
        (2 : ℝ) ^ H.card =
        ((Fib S0).card + (Fib S1).card + (Fib S2).card + (Fib S3).card +
         (Fib S4).card + (Fib S5).card + (Fib S6).card + (Fib S7).card : ℝ) := by
      field_simp
    linarith
  have hnat : F.card ≤ 4 * 2 ^ H.card := by exact_mod_cast hreal
  rw [hpow]; omega

private lemma case1_proof (n : ℕ) (F : Finset (Finset ℕ)) (hF : ∀ B ∈ F, B ⊆ Icc 1 n)
    (hI : SumIntersecting F) {a b c d : ℕ}
    (ha_pos : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hgeom : ¬ (b = 2 * a ∧ c = 4 * a ∧ d = 8 * a))
    (hAF : ({a, b, c, d} : Finset ℕ) ∈ F) (hAcard : ({a, b, c, d} : Finset ℕ).card = 4) :
    4 * F.card ≤ 2 ^ n := by
  let A4 : Finset ℕ := {a, b, c, d}
  have hAn : A4 ⊆ Icc 1 n := hF A4 hAF
  let H : Finset ℕ := (Icc 1 n) \ A4
  have hH_card : H.card + 4 = n := by
    have h1 := card_sdiff_add_card_eq_card hAn
    dsimp only [H, A4] at h1 ⊢
    rw [Nat.card_Icc, hAcard] at h1
    omega
  have hpow : 2 ^ n = 16 * 2 ^ H.card := by
    have : n = 4 + H.card := by omega
    rw [this, pow_add]; norm_num
  have hdisj_AH : Disjoint A4 H := disjoint_sdiff
  have hB_decomp : ∀ B ∈ F, B = (B ∩ A4) ∪ (B \ A4) ∧ B ∩ A4 ∈ A4.powerset ∧ B \ A4 ∈ H.powerset := by
    intro B hB
    refine ⟨by ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto,
      mem_powerset.mpr inter_subset_right, mem_powerset.mpr ?_⟩
    exact sdiff_subset_sdiff (hF B hB) Subset.rfl
  have hB_valid : ∀ B ∈ F, HasSum (B ∩ A4) := fun B hB => hI B hB A4 hAF
  let e : Fin 4 → ℕ := fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d
  have he_inj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [e] at hij ⊢ <;> omega
  have he_img : (Finset.univ : Finset (Fin 4)).image e = A4 := by
    ext x; simp only [mem_image, mem_univ, true_and, A4, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [e]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  let V : Finset (Finset (Fin 4)) := Finset.univ.filter (fun T => HasSum (T.image e))
  have hV2 : ∀ T ∈ V, 2 ≤ T.card := by
    intro T hT
    have hhs : HasSum (T.image e) := (mem_filter.mp hT).2
    have hpos : ∀ x ∈ T.image e, 0 < x := by
      intro x hx; rcases mem_image.mp hx with ⟨i, _, rfl⟩
      fin_cases i <;> simp [e] <;> omega
    have hc := hasSum_of_pos_card_ge_two hpos hhs
    rwa [card_image_of_injective T he_inj] at hc
  have hP2 : (V.filter (fun T => T.card = 2)).card ≤ 2 := by
    let P01 : Finset (Fin 4) := {0, 1}
    let P02 : Finset (Fin 4) := {0, 2}
    let P03 : Finset (Fin 4) := {0, 3}
    let P12 : Finset (Fin 4) := {1, 2}
    let P13 : Finset (Fin 4) := {1, 3}
    let P23 : Finset (Fin 4) := {2, 3}
    have h01 : P01 ∈ V ↔ b = 2 * a := by
      simp only [V, mem_filter, mem_univ, true_and, P01, image_insert, image_singleton, e]
      exact hasSum_pair_iff ha_pos hab
    have h02 : P02 ∈ V ↔ c = 2 * a := by
      simp only [V, mem_filter, mem_univ, true_and, P02, image_insert, image_singleton, e]
      exact hasSum_pair_iff ha_pos (hab.trans hbc)
    have h03 : P03 ∈ V ↔ d = 2 * a := by
      simp only [V, mem_filter, mem_univ, true_and, P03, image_insert, image_singleton, e]
      exact hasSum_pair_iff ha_pos ((hab.trans hbc).trans hcd)
    have h12 : P12 ∈ V ↔ c = 2 * b := by
      simp only [V, mem_filter, mem_univ, true_and, P12, image_insert, image_singleton, e]
      exact hasSum_pair_iff (by omega) hbc
    have h13 : P13 ∈ V ↔ d = 2 * b := by
      simp only [V, mem_filter, mem_univ, true_and, P13, image_insert, image_singleton, e]
      exact hasSum_pair_iff (by omega) (hbc.trans hcd)
    have h23 : P23 ∈ V ↔ d = 2 * c := by
      simp only [V, mem_filter, mem_univ, true_and, P23, image_insert, image_singleton, e]
      exact hasSum_pair_iff (by omega) hcd
    have hsub6 : V.filter (fun T => T.card = 2) ⊆
        (({P01, P02, P03, P12, P13, P23} : Finset (Finset (Fin 4))).filter (· ∈ V)) := by
      intro T hT
      rcases mem_filter.mp hT with ⟨hTV, hT2⟩
      refine mem_filter.mpr ⟨?_, hTV⟩
      rcases card_eq_two.mp hT2 with ⟨i, j, hij, rfl⟩
      fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
      all_goals decide
    have hcard6 : (({P01, P02, P03, P12, P13, P23} : Finset (Finset (Fin 4))).filter (· ∈ V)).card =
        (if P01 ∈ V then 1 else 0) + (if P02 ∈ V then 1 else 0) + (if P03 ∈ V then 1 else 0) +
        (if P12 ∈ V then 1 else 0) + (if P13 ∈ V then 1 else 0) + (if P23 ∈ V then 1 else 0) := by
      have hd1 : P01 ∉ ({P02, P03, P12, P13, P23} : Finset (Finset (Fin 4))) := by decide
      have hd2 : P02 ∉ ({P03, P12, P13, P23} : Finset (Finset (Fin 4))) := by decide
      have hd3 : P03 ∉ ({P12, P13, P23} : Finset (Finset (Fin 4))) := by decide
      have hd4 : P12 ∉ ({P13, P23} : Finset (Finset (Fin 4))) := by decide
      have hd5 : P13 ∉ ({P23} : Finset (Finset (Fin 4))) := by decide
      simp only [Finset.card_filter, Finset.sum_insert hd1, Finset.sum_insert hd2,
        Finset.sum_insert hd3, Finset.sum_insert hd4, Finset.sum_insert hd5, Finset.sum_singleton]
      omega
    have hle := card_le_card hsub6
    rw [hcard6] at hle
    by_cases c01 : P01 ∈ V <;> by_cases c02 : P02 ∈ V <;> by_cases c03 : P03 ∈ V <;>
      by_cases c12 : P12 ∈ V <;> by_cases c13 : P13 ∈ V <;> by_cases c23 : P23 ∈ V
    all_goals
      simp only [c01, c02, c03, c12, c13, c23, ↓reduceIte] at hle
      try omega
      try (rw [h01] at c01)
      try (rw [h02] at c02)
      try (rw [h03] at c03)
      try (rw [h12] at c12)
      try (rw [h13] at c13)
      try (rw [h23] at c23)
      try omega
  let L (C : Finset ℕ) : Finset (Finset (Fin 4)) :=
    Finset.univ.filter (fun T => T.image e ∪ C ∈ F)
  have hL_sub : ∀ C ∈ H.powerset, L C ⊆ V := by
    intro C hC T hT
    have hmem : T.image e ∪ C ∈ F := (mem_filter.mp hT).2
    have hhs : HasSum ((T.image e ∪ C) ∩ A4) := hB_valid _ hmem
    have heq : (T.image e ∪ C) ∩ A4 = T.image e := by
      ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hxT | hxC, hxA⟩
        · exact hxT
        · exfalso; exact disjoint_left.mp hdisj_AH hxA ((mem_powerset.mp hC) hxC)
      · intro hxT
        have hxA : x ∈ A4 := he_img ▸ (image_subset_image (subset_univ T) hxT)
        exact ⟨Or.inl hxT, hxA⟩
    rw [heq] at hhs
    exact mem_filter.mpr ⟨mem_univ T, hhs⟩
  have hLR_inter : ∀ C ∈ H.powerset, ∀ S ∈ L C, ∀ T ∈ L (H \ C), S ∩ T ∈ V := by
    intro C hC S hS T hT
    have hSF : S.image e ∪ C ∈ F := (mem_filter.mp hS).2
    have hTF : T.image e ∪ (H \ C) ∈ F := (mem_filter.mp hT).2
    have hhs : HasSum ((S.image e ∪ C) ∩ (T.image e ∪ (H \ C))) := hI _ hSF _ hTF
    have heq : (S.image e ∪ C) ∩ (T.image e ∪ (H \ C)) = (S ∩ T).image e := by
      ext x; simp only [mem_inter, mem_union, mem_sdiff, mem_image]
      constructor
      · rintro ⟨⟨i, hiS, rfl⟩ | hxC, ⟨j, hjT, hij⟩ | ⟨hxH, hxnotC⟩⟩
        · exact ⟨i, ⟨hiS, he_inj hij ▸ hjT⟩, rfl⟩
        · exfalso; exact disjoint_left.mp hdisj_AH (he_img ▸ mem_image_of_mem e (mem_univ i)) hxH
        · exfalso; exact disjoint_left.mp hdisj_AH (he_img ▸ hij ▸ mem_image_of_mem e (mem_univ j))
            ((mem_powerset.mp hC) hxC)
        · exact absurd hxC hxnotC
      · rintro ⟨i, ⟨hiS, hiT⟩, rfl⟩
        exact ⟨Or.inl ⟨i, hiS, rfl⟩, Or.inl ⟨i, hiT, rfl⟩⟩
    rw [heq] at hhs
    exact mem_filter.mpr ⟨mem_univ _, hhs⟩
  have hpair8 : ∀ C ∈ H.powerset, (L C).card + (L (H \ C)).card ≤ 8 := fun C hC =>
    pair_bound_fin4 V (L C) (L (H \ C)) hV2 hP2 (hL_sub C hC)
      (hL_sub (H \ C) (mem_powerset.mpr sdiff_subset)) (hLR_inter C hC)
  have hsum_F : ∑ C ∈ H.powerset, (L C).card = F.card := by
    have hcard_eq : F.card = (H.powerset.sigma L).card := by
      refine Finset.card_bij (fun B _ => ⟨B \ A4, Finset.univ.filter (fun i => e i ∈ B)⟩) ?_ ?_ ?_
      · intro B hB
        refine mem_sigma.mpr ⟨(hB_decomp B hB).2.2, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        have himg_eq : (Finset.univ.filter (fun i => e i ∈ B)).image e = B ∩ A4 := by
          ext x; simp only [mem_image, mem_filter, mem_univ, true_and, mem_inter]
          constructor
          · rintro ⟨i, hiB, rfl⟩
            exact ⟨hiB, he_img ▸ mem_image_of_mem e (mem_univ i)⟩
          · rintro ⟨hxB, hxA⟩
            rw [← he_img] at hxA
            rcases mem_image.mp hxA with ⟨i, _, rfl⟩
            exact ⟨i, hxB, rfl⟩
        rw [himg_eq, ← (hB_decomp B hB).1]
        exact hB
      · intro B1 hB1 B2 hB2 heq
        have h1 : B1 \ A4 = B2 \ A4 := congrArg Sigma.fst heq
        have h2 : Finset.univ.filter (fun i => e i ∈ B1) = Finset.univ.filter (fun i => e i ∈ B2) :=
          eq_of_heq (Sigma.mk.inj heq).2
        have h3 : B1 ∩ A4 = B2 ∩ A4 := by
          ext x; simp only [mem_inter]
          constructor
          · rintro ⟨hx1, hxA⟩
            rw [← he_img] at hxA; rcases mem_image.mp hxA with ⟨i, _, rfl⟩
            have hi : i ∈ Finset.univ.filter (fun j => e j ∈ B1) := mem_filter.mpr ⟨mem_univ i, hx1⟩
            rw [h2] at hi
            exact ⟨(mem_filter.mp hi).2, he_img ▸ mem_image_of_mem e (mem_univ i)⟩
          · rintro ⟨hx2, hxA⟩
            rw [← he_img] at hxA; rcases mem_image.mp hxA with ⟨i, _, rfl⟩
            have hi : i ∈ Finset.univ.filter (fun j => e j ∈ B2) := mem_filter.mpr ⟨mem_univ i, hx2⟩
            rw [← h2] at hi
            exact ⟨(mem_filter.mp hi).2, he_img ▸ mem_image_of_mem e (mem_univ i)⟩
        rw [(hB_decomp B1 hB1).1, (hB_decomp B2 hB2).1, h1, h3]
      · rintro ⟨C, T⟩ hCT
        rcases mem_sigma.mp hCT with ⟨hCH, hTL⟩
        have hBF : T.image e ∪ C ∈ F := (mem_filter.mp hTL).2
        refine ⟨T.image e ∪ C, hBF, ?_⟩
        have hdiff : (T.image e ∪ C) \ A4 = C := by
          ext x; simp only [mem_sdiff, mem_union]
          constructor
          · rintro ⟨hxT | hxC, hxnotA⟩
            · exact absurd (he_img ▸ image_subset_image (subset_univ T) hxT) hxnotA
            · exact hxC
          · intro hxC
            exact ⟨Or.inr hxC, fun hxA => disjoint_left.mp hdisj_AH hxA ((mem_powerset.mp hCH) hxC)⟩
        have hfilt : Finset.univ.filter (fun i => e i ∈ T.image e ∪ C) = T := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_union]
          constructor
          · rintro (hiT | hiC)
            · rcases mem_image.mp hiT with ⟨j, hjT, hij⟩
              exact he_inj hij ▸ hjT
            · exfalso
              exact disjoint_left.mp hdisj_AH (he_img ▸ mem_image_of_mem e (mem_univ i))
                ((mem_powerset.mp hCH) hiC)
          · intro hiT; exact Or.inl (mem_image_of_mem e hiT)
        exact Sigma.ext hdiff (heq_of_eq hfilt)
    rw [hcard_eq, card_sigma]
  have hcompl_sum : ∑ C ∈ H.powerset, (L (H \ C)).card = ∑ C ∈ H.powerset, (L C).card := by
    refine Finset.sum_nbij (fun C => H \ C) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro C _; exact mem_powerset.mpr sdiff_subset
    · intro C1 hC1 C2 hC2 heq
      have := congrArg (fun S => H \ S) heq
      simpa [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_coe.mp hC1)),
             Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_coe.mp hC2))] using this
    · intro C hC
      exact ⟨H \ C, mem_coe.mpr (mem_powerset.mpr sdiff_subset),
        Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_coe.mp hC))⟩
  have h2F : 2 * F.card ≤ 8 * 2 ^ H.card := by
    calc 2 * F.card
        = (∑ C ∈ H.powerset, (L C).card) + (∑ C ∈ H.powerset, (L (H \ C)).card) := by
          rw [hcompl_sum, hsum_F]; omega
      _ = ∑ C ∈ H.powerset, ((L C).card + (L (H \ C)).card) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ _C ∈ H.powerset, 8 := Finset.sum_le_sum hpair8
      _ = 8 * 2 ^ H.card := by simp [mul_comm]
  rw [hpow]; omega


theorem main_proof : OMA.R_arxiv_2304_14167_R2.H1 := by
  intro n F hF hI _ ⟨A, hAF, hAcard⟩
  have hAn : A ⊆ Icc 1 n := hF A hAF
  obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := card_eq_four_sorted hAcard
  have ha_pos : 0 < a := (mem_Icc.mp (hAn (by simp))).1
  have hd_le : d ≤ n := (mem_Icc.mp (hAn (by simp))).2
  by_cases hgeom : b = 2 * a ∧ c = 4 * a ∧ d = 8 * a
  · exact case2_proof n F hF hI ha_pos hd_le hgeom.1 hgeom.2.1 hgeom.2.2 hAF hAcard
  · exact case1_proof n F hF hI ha_pos hab hbc hcd hgeom hAF hAcard

end Arxiv230414167R2H1Proof

theorem OMA.solution : OMA.R_arxiv_2304_14167_R2.H1 :=
  Arxiv230414167R2H1Proof.main_proof
