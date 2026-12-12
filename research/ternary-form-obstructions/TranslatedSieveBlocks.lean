import Mathlib

/-!
# Uniform bounds from a complete CRT period

The translated block estimates are reproduced from
`research/lean/Research/UniformBlockDensity.lean` and
`research/lean/Research/IdonealSieveDensity.lean` in original research
PR [#227450](https://github.com/lefttosolve2/open-math-agents/pull/227450).
-/

open Filter Finset
open scoped Topology Function BigOperators

namespace TernaryObstructions.BoundedCoordinate
/-- Number of marked integers in the half-open interval [b,b+N). -/
noncomputable def count (F : Set ℕ) (b N : ℕ) : ℕ := by
  classical
  exact ((range N).filter fun i => b+i ∈ F).card

def ZeroDensity (F : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ b N : ℕ, N₀ ≤ N → (count F b N : ℝ) ≤ ε * N

private theorem count_mono (F : Set ℕ) (b : ℕ) {M N : ℕ} (h : M ≤ N) :
    count F b M ≤ count F b N := by
  classical
  exact card_le_card (filter_subset_filter _ (range_mono h))

private theorem count_add (F : Set ℕ) (b M N : ℕ) :
    count F b (M+N) = count F b M + count F (b+M) N := by
  classical
  simp only [count, card_filter, sum_range_add, Nat.add_assoc]

private theorem count_mul {F : Set ℕ} {L C : ℕ} (h : ∀ b, count F b L ≤ C) (q b : ℕ) :
    count F b (q*L) ≤ q*C := by
  induction q with
  | zero => simp [count]
  | succ q ih =>
    rw [Nat.succ_mul,Nat.succ_mul,count_add]
    exact Nat.add_le_add ih (h _)

/-- A single uniform block estimate also bounds all longer translated intervals. -/
theorem from_one_block {F : Set ℕ} {L C : ℕ} (hL : 0 < L)
    (h : ∀ b, count F b L ≤ C) (b N : ℕ) (hN : L ≤ N) :
    (count F b N : ℝ) ≤ 2 * ((C : ℝ) / L) * N := by
  let q := N/L
  have hq : 0 < q := Nat.div_pos hN hL
  have hfull : q*L ≤ N := Nat.div_mul_le_self N L
  have hcover : N ≤ (q+1)*L := by
    have hd := Nat.mod_add_div N L
    have hr := Nat.mod_lt N hL
    change N % L + L*q = N at hd
    nlinarith
  have hnat : count F b N ≤ (2*q)*C :=
    (count_mono F b hcover).trans ((count_mul h (q+1) b).trans
      (Nat.mul_le_mul_right C (by omega)))
  have hcnt : (count F b N : ℝ) ≤ (2*(q : ℝ))*C := by exact_mod_cast hnat
  have hlen : (q : ℝ)*L ≤ N := by exact_mod_cast hfull
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  calc
    _ ≤ (2*(q : ℝ))*C := hcnt
    _ = (2*((C : ℝ)/L)) * ((q : ℝ)*L) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlen (by positivity)

/-- On every interval of length equal to the product of the moduli, each
admissible tuple of residues occurs at most once. -/
theorem crt_block_bound {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (cop : Pairwise (Nat.Coprime on q)) (a : ∀ i, Finset (ZMod (q i)))
    (F : Set ℕ) (b : ℕ) (pass : ∀ n ∈ F, b ≤ n → ∀ i, (n : ZMod (q i)) ∈ a i) :
    count F b (∏ i, q i) ≤ ∏ i, (a i).card := by
  classical
  let L := ∏ i, q i
  let A := (range L).filter fun j => b + j ∈ F
  let residues (v : A) (i : ι) : a i :=
    ⟨((b + v.val : ℕ) : ZMod (q i)), pass _ (mem_filter.mp v.2).2 (by omega) i⟩
  have inj : Function.Injective residues := by
    intro v w eq
    have z : ((b + v.val : ℕ) : ZMod L) = ((b + w.val : ℕ) : ZMod L) := by
      apply (ZMod.prodEquivPi q cop).injective
      funext i
      simpa only [ZMod.prodEquivPi_apply, map_natCast] using
        (congrArg Subtype.val (congrFun eq i))
    simp only [Nat.cast_add, add_right_inj] at z
    have hv := mem_range.mp (mem_filter.mp v.2).1
    have hw := mem_range.mp (mem_filter.mp w.2).1
    apply Subtype.ext
    simpa only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw] using z
  simpa [A, L, count] using Fintype.card_le_of_injective residues inj

/-- A finite union of uniformly sparse sets remains uniformly sparse. -/
theorem ZeroDensity.union {F G : Set ℕ} (hF : ZeroDensity F) (hG : ZeroDensity G) :
    ZeroDensity (F ∪ G) := by
  classical
  intro ε pos
  obtain ⟨M,hm⟩ := hF (ε/2) (half_pos pos)
  obtain ⟨K,hk⟩ := hG (ε/2) (half_pos pos)
  refine ⟨max M K, fun b N h => ?_⟩
  have sub : (range N).filter (fun i => b+i ∈ F ∪ G) ⊆
      (range N).filter (fun i => b+i ∈ F) ∪ (range N).filter (fun i => b+i ∈ G) := by
    intro i hi
    obtain ⟨r,s⟩ := mem_filter.mp hi
    rcases s with f|g
    · exact mem_union_left _ (mem_filter.mpr ⟨r,f⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨r,g⟩)
  have z : (count (F∪G) b N:ℝ) ≤ (count F b N:ℝ) + count G b N := by
    rw [←Nat.cast_add]
    apply Nat.cast_le.mpr
    unfold count
    convert (card_le_card sub).trans (card_union_le ..) using 2 <;> congr 1
  linarith only [z,hm b N ((le_max_left ..).trans h),hk b N ((le_max_right ..).trans h)]

/-- Adding a nonnegative fixed shift preserves uniform zero density, including
in intervals whose lower endpoint precedes the shift. -/
theorem ZeroDensity.translate {F : Set ℕ} (hF : ZeroDensity F) (s : ℕ) :
    ZeroDensity {n | ∃ m ∈ F, n = m+s} := by
  classical
  intro ε pos
  obtain ⟨L,hL⟩ := hF ε pos
  refine ⟨L, fun b N h => le_trans ?_ (hL (b-s) N h)⟩
  apply Nat.cast_le.mpr
  change ((range N).filter fun i => ∃ m ∈ F, b+i = m+s).card ≤ _
  apply card_le_card_of_injOn (fun i => b+i-s-(b-s))
  · intro i hi
    obtain ⟨r,m,hm,eq⟩ := mem_filter.mp hi
    have lt := mem_range.mp r
    apply mem_filter.mpr
    change b+i-s-(b-s) ∈ range N ∧ b-s+(b+i-s-(b-s)) ∈ F
    exact ⟨mem_range.mpr (by omega), (show b-s+(b+i-s-(b-s))=m by omega) ▸ hm⟩
  · intro i hi j hj eq
    obtain ⟨_,m,_,e⟩ := mem_filter.mp hi
    obtain ⟨_,v,_,f⟩ := mem_filter.mp hj
    change b+i-s-(b-s)=b+j-s-(b-s) at eq
    omega

end TernaryObstructions.BoundedCoordinate
