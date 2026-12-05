import FormalConjectures.ErdosProblems.«7»
import Mathlib

/-!
# Non-squarefree `p²`-free repeated-prime reduction for Erdős Problem 7

Generalizes `Erdos7.erdos_7.R3` (Harrington–Sun–Wong, arXiv:2104.00602, Theorem 3.2) by
dropping the global `Squarefree` requirement on moduli: only `¬ p ^ 2 ∣ c.1` is required
for the repeated odd prime `p`, allowing arbitrary odd prime powers `q ^ a` for all `q ≠ p`.

This reduction proves both the CRT fiber extraction and the full constructive power-branch
transformation directly inside `main`, leaving only:
* `H1`: existence of an odd `p²`-free covering system where `p` occurs twice with distinct
  residues modulo `p` (strictly weaker than `R3.H1`, corresponding to `t_p ≤ 2` with `p² ∤ m`).
* `H2`: residue-swapping normalization placing the two `p`-classes at `(p, 0)` and `(p, 1)`.
-/

namespace OMA.R_Erdos7_erdos_7_R4

/-- Existence of a finite odd `p²`-free covering system in which an odd prime `p` occurs twice
with distinct residues modulo `p`, and all other moduli are distinct, odd, `> 1`, and not
divisible by `p ^ 2`. Unlike `R3.H1`, prime powers `q ^ a` (`q ≠ p`) are allowed freely. -/
def H1 : Prop :=
  let IsP2FreeDoubleCover : ℕ → Finset (ℕ × ℤ) → Prop := fun p F =>
    p.Prime ∧ 3 ≤ p ∧
      (∀ z : ℤ, ∃ c ∈ F, (c.1 : ℤ) ∣ z - c.2) ∧
      (∀ c ∈ F, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ^ 2 ∣ c.1) ∧
      ((F.filter fun c => c.1 = p).card = 2) ∧
      (∀ c ∈ F, ∀ d ∈ F, c.1 = p → d.1 = p → c ≠ d → ¬ (p : ℤ) ∣ c.2 - d.2) ∧
      (∀ c ∈ F, ∀ d ∈ F, c.1 = d.1 → c.1 ≠ p → c = d)
  ∃ p : ℕ, ∃ F : Finset (ℕ × ℤ), IsP2FreeDoubleCover p F

/-- Residue-swapping normalization for odd `p²`-free double covers: places the two classes modulo
`p` at `(p, 0)` and `(p, 1)` while preserving all moduli and `p²`-freeness. -/
def H2 : Prop :=
  let IsP2FreeDoubleCover : ℕ → Finset (ℕ × ℤ) → Prop := fun p F =>
    p.Prime ∧ 3 ≤ p ∧
      (∀ z : ℤ, ∃ c ∈ F, (c.1 : ℤ) ∣ z - c.2) ∧
      (∀ c ∈ F, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ^ 2 ∣ c.1) ∧
      ((F.filter fun c => c.1 = p).card = 2) ∧
      (∀ c ∈ F, ∀ d ∈ F, c.1 = p → d.1 = p → c ≠ d → ¬ (p : ℤ) ∣ c.2 - d.2) ∧
      (∀ c ∈ F, ∀ d ∈ F, c.1 = d.1 → c.1 ≠ p → c = d)
  ∀ p : ℕ, ∀ F : Finset (ℕ × ℤ), IsP2FreeDoubleCover p F →
    ∃ F' : Finset (ℕ × ℤ), IsP2FreeDoubleCover p F' ∧
      (p, (0 : ℤ)) ∈ F' ∧ (p, (1 : ℤ)) ∈ F'

lemma not_dvd_div_of_not_sq_dvd {p m : ℕ} (hnsq : ¬ p ^ 2 ∣ m) (hd : p ∣ m) :
    ¬ p ∣ (m / p) := by
  intro ⟨k, hk⟩
  apply hnsq
  refine ⟨k, ?_⟩
  have hm : p * (m / p) = m := Nat.mul_div_cancel' hd
  calc m = p * (m / p) := hm.symm
    _ = p * (p * k) := by rw [hk]
    _ = p ^ 2 * k := by ring

private lemma crt_combine {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) {z r₁ r₂ : ℤ}
    (h1 : (m₁ : ℤ) ∣ z - r₁) (h2 : (m₂ : ℤ) ∣ z - r₂) :
    ((m₁ * m₂ : ℕ) : ℤ) ∣ z - (r₁ * ((m₂ : ℤ) * Nat.gcdB m₁ m₂) + r₂ * ((m₁ : ℤ) * Nat.gcdA m₁ m₂)) := by
  have hbez : (m₁ : ℤ) * Nat.gcdA m₁ m₂ + (m₂ : ℤ) * Nat.gcdB m₁ m₂ = 1 := by
    have := Nat.gcd_eq_gcd_ab m₁ m₂
    rw [hcop.gcd_eq_one, Nat.cast_one] at this
    exact this.symm
  have hl : (m₁ : ℤ) ∣ (r₁ * ((m₂ : ℤ) * Nat.gcdB m₁ m₂) + r₂ * ((m₁ : ℤ) * Nat.gcdA m₁ m₂)) - r₁ := by
    refine ⟨(r₂ - r₁) * Nat.gcdA m₁ m₂, ?_⟩
    have hsub : (m₂ : ℤ) * Nat.gcdB m₁ m₂ = 1 - (m₁ : ℤ) * Nat.gcdA m₁ m₂ := by linarith
    rw [hsub]; ring
  have hr : (m₂ : ℤ) ∣ (r₁ * ((m₂ : ℤ) * Nat.gcdB m₁ m₂) + r₂ * ((m₁ : ℤ) * Nat.gcdA m₁ m₂)) - r₂ := by
    refine ⟨(r₁ - r₂) * Nat.gcdB m₁ m₂, ?_⟩
    have hsub : (m₁ : ℤ) * Nat.gcdA m₁ m₂ = 1 - (m₂ : ℤ) * Nat.gcdB m₁ m₂ := by linarith
    rw [hsub]; ring
  have h1' : (m₁ : ℤ) ∣ z - (r₁ * ((m₂ : ℤ) * Nat.gcdB m₁ m₂) + r₂ * ((m₁ : ℤ) * Nat.gcdA m₁ m₂)) := by
    have heq : z - (r₁ * ((m₂ : ℤ) * Nat.gcdB m₁ m₂) + r₂ * ((m₁ : ℤ) * Nat.gcdA m₁ m₂)) =
        (z - r₁) - ((r₁ * ((m₂ : ℤ) * Nat.gcdB m₁ m₂) + r₂ * ((m₁ : ℤ) * Nat.gcdA m₁ m₂)) - r₁) := by ring
    rw [heq]; exact dvd_sub h1 hl
  have h2' : (m₂ : ℤ) ∣ z - (r₁ * ((m₂ : ℤ) * Nat.gcdB m₁ m₂) + r₂ * ((m₁ : ℤ) * Nat.gcdA m₁ m₂)) := by
    have heq : z - (r₁ * ((m₂ : ℤ) * Nat.gcdB m₁ m₂) + r₂ * ((m₁ : ℤ) * Nat.gcdA m₁ m₂)) =
        (z - r₂) - ((r₁ * ((m₂ : ℤ) * Nat.gcdB m₁ m₂) + r₂ * ((m₁ : ℤ) * Nat.gcdA m₁ m₂)) - r₂) := by ring
    rw [heq]; exact dvd_sub h2 hr
  rw [Nat.cast_mul]
  exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd h1' h2'

private lemma exists_max_pow_dvd {p : ℕ} (k : ℕ) (z : ℤ) (hnd : ¬ ((p ^ k : ℕ) : ℤ) ∣ z) :
    ∃ i < k, ((p ^ i : ℕ) : ℤ) ∣ z ∧ ¬ ((p ^ (i + 1) : ℕ) : ℤ) ∣ z := by
  induction k with
  | zero => exfalso; exact hnd (by simp)
  | succ n ih =>
    by_cases h : ((p ^ n : ℕ) : ℤ) ∣ z
    · exact ⟨n, Nat.lt_succ_self n, h, hnd⟩
    · obtain ⟨i, hi, h1, h2⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩

private lemma pow_mul_eq_imp {p a b m₁ m₂ : ℕ} (hp : p.Prime)
    (hm₁ : ¬ p ∣ m₁) (hm₂ : ¬ p ∣ m₂) (heq : p ^ a * m₁ = p ^ b * m₂) :
    a = b ∧ m₁ = m₂ := by
  have hp_pos : 0 < p := hp.pos
  have hab : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : p ^ b = p ^ a * p ^ (b - a) := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
      rw [hpow, mul_assoc] at heq
      have hcancel : m₁ = p ^ (b - a) * m₂ := Nat.mul_left_cancel (pow_pos hp_pos a) heq
      exact hm₁ (hcancel ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m₂)
    · have hpow : p ^ a = p ^ b * p ^ (a - b) := by
        rw [← pow_add, Nat.add_sub_of_le hgt.le]
      rw [hpow, mul_assoc] at heq
      have hcancel : p ^ (a - b) * m₁ = m₂ := Nat.mul_left_cancel (pow_pos hp_pos b) heq
      exact hm₂ (hcancel ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m₁)
  subst hab
  exact ⟨rfl, Nat.mul_left_cancel (pow_pos hp_pos a) heq⟩

private lemma integer_cover (S : Finset ℕ) (r : ℕ → ℤ)
    (valid : ∀ d ∈ S, 1 < d ∧ Odd d)
    (cover : ∀ z : ℤ, ∃ d ∈ S, (d : ℤ) ∣ z - r d) :
    ∃ C : StrictCoveringSystem ℤ, ∀ i, ¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤ := by
  classical
  let I : S → Ideal ℤ := fun i => Ideal.span {(i.val : ℤ)}
  have gen (i : S) : (i.val : ℤ) ∈ I i := Ideal.subset_span (Set.mem_singleton _)
  have proper (i : S) : I i ≠ ⊤ := by
    intro heq
    have hmem : (1 : ℤ) ∈ I i := by rw [heq]; trivial
    have hNat : i.val ∣ 1 := by exact_mod_cast Ideal.mem_span_singleton.mp hmem
    exact (ne_of_gt (valid i i.property).1) (Nat.dvd_one.mp hNat)
  refine ⟨{
    ι := S
    residue := fun i => r i
    moduli := I
    unionCovers := ?_
    ne_bot := ?_
    ne_top := proper
    injective_moduli := ?_
  }, ?_⟩
  · apply Set.eq_univ_of_forall
    intro z
    obtain ⟨d, hd, hdiv⟩ := cover z
    refine Set.mem_iUnion.mpr ⟨⟨d, hd⟩, r d, rfl, z - r d, Ideal.mem_span_singleton.mpr hdiv, ?_⟩
    change r d + (z - r d) = z; omega
  · intro i heq
    have hmem := gen i
    rw [heq] at hmem
    have hz : (i.val : ℤ) = 0 := hmem
    have hn : i.val = 0 := by exact_mod_cast hz
    have := (valid i i.property).1; omega
  · intro i j heq
    apply Subtype.ext
    have hi : (i.val : ℤ) ∈ I j := heq ▸ gen i
    have hj : (j.val : ℤ) ∈ I i := heq.symm ▸ gen j
    have hij : (i.val : ℤ) ∣ (j.val : ℤ) := Ideal.mem_span_singleton.mp hj
    have hji : (j.val : ℤ) ∣ (i.val : ℤ) := Ideal.mem_span_singleton.mp hi
    exact Nat.dvd_antisymm (by exact_mod_cast hij) (by exact_mod_cast hji)
  · intro i
    refine ⟨?_, proper i⟩
    intro hle
    have hNat : 2 ∣ i.val := by exact_mod_cast Ideal.mem_span_singleton.mp (hle (gen i))
    obtain ⟨k, hk⟩ := (valid i i.property).2
    obtain ⟨l, hl⟩ := hNat
    omega

theorem main : H1 → H2 → type_of% @Erdos7.erdos_7 := by
  classical
  intro h1 h2
  obtain ⟨p, F₀, hF₀⟩ := h1
  obtain ⟨F, ⟨hp, hp3, hcov, hmod, hcard, hdiff, huniq⟩, hmem0, hmem1⟩ := h2 p F₀ hF₀
  -- Step 1: Extract fiber coverings `B` and `L ξ` (`2 ≤ ξ < p`) using only `¬ p ^ 2 ∣ c.1`
  have hpair_ne : (p, (0 : ℤ)) ≠ (p, (1 : ℤ)) := fun h => by
    have := congrArg Prod.snd h; norm_num at this
  have hfilt : F.filter (fun c => c.1 = p) = {(p, (0 : ℤ)), (p, (1 : ℤ))} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hmem0, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hmem1, rfl⟩
    · rw [hcard, Finset.card_pair hpair_ne]
  let B : Finset (ℕ × ℤ) := F.filter (fun c => ¬ p ∣ c.1)
  let L : Fin p → Finset (ℕ × ℤ) := fun ξ =>
    (F.filter (fun c => p ∣ c.1 ∧ c.1 ≠ p ∧ c.2 % (p : ℤ) = (ξ.val : ℤ))).image
      (fun c => (c.1 / p, c.2))
  let strip : ℕ × ℤ → ℕ := fun c => if p ∣ c.1 then c.1 / p else c.1
  let M : ℕ := ∏ c ∈ F, strip c
  have hpM : Nat.Coprime p M := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    rw [hp.prime.dvd_finset_prod_iff] at hd
    obtain ⟨c, hcF, hpc⟩ := hd
    dsimp only [strip] at hpc
    split_ifs at hpc with h
    · exact not_dvd_div_of_not_sq_dvd (hmod c hcF).2.2 h hpc
    · exact h hpc
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hpM
  have hB : ∀ c ∈ B, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ∣ c.1 := fun c hc =>
    let ⟨hcF, hnd⟩ := Finset.mem_filter.mp hc
    ⟨(hmod c hcF).1, (hmod c hcF).2.1, hnd⟩
  have hL : ∀ ξ : Fin p, ∀ c ∈ L ξ, 1 < c.1 ∧ Odd c.1 ∧ ¬ p ∣ c.1 := by
    intro ξ c hcL
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hcL
    obtain ⟨hdF, hpd, hdne, _⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd1, hdodd, hdnsq⟩ := hmod d hdF
    have hdmul : p * (d.1 / p) = d.1 := Nat.mul_div_cancel' hpd
    refine ⟨?_, ?_, not_dvd_div_of_not_sq_dvd hdnsq hpd⟩
    · by_contra hle
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : d.1 / p ≤ 1) with hq | hq
      · rw [hq, mul_zero] at hdmul; omega
      · rw [hq, mul_one] at hdmul; exact hdne hdmul.symm
    · rw [← hdmul] at hdodd
      exact (Nat.odd_mul.mp hdodd).2
  have hfiber : ∀ ξ : Fin p, 2 ≤ ξ.val → ∀ z : ℤ,
      (∃ c ∈ B, (c.1 : ℤ) ∣ z - c.2) ∨ ∃ c ∈ L ξ, (c.1 : ℤ) ∣ z - c.2 := by
    intro ξ hξ2 z
    let w : ℤ := (ξ.val : ℤ) * (v * (M : ℤ)) + z * (u * (p : ℤ))
    have hw_p : (p : ℤ) ∣ w - (ξ.val : ℤ) := by
      refine ⟨(z - (ξ.val : ℤ)) * u, ?_⟩
      have h1 : v * (M : ℤ) = 1 - u * (p : ℤ) := by linarith
      dsimp only [w]; rw [h1]; ring
    have hw_M : (M : ℤ) ∣ w - z := by
      refine ⟨((ξ.val : ℤ) - z) * v, ?_⟩
      have h1 : u * (p : ℤ) = 1 - v * (M : ℤ) := by linarith
      dsimp only [w]; rw [h1]; ring
    obtain ⟨c, hcF, hcdiv⟩ := hcov w
    by_cases hcp : c.1 = p
    · have hc_in : c ∈ F.filter (fun x => x.1 = p) := Finset.mem_filter.mpr ⟨hcF, hcp⟩
      rw [hfilt] at hc_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
      exfalso
      rcases hc_in with rfl | rfl
      · have hpd' : p ∣ ξ.val := Int.ofNat_dvd.mp (by simpa using dvd_sub hcdiv hw_p)
        exact absurd (Nat.le_of_dvd (by omega) hpd') (not_le_of_gt ξ.isLt)
      · have h1 : (p : ℤ) ∣ w - 1 := hcdiv
        have hpd : (p : ℤ) ∣ ((ξ.val - 1 : ℕ) : ℤ) := by
          have hcast : ((ξ.val - 1 : ℕ) : ℤ) = (w - 1) - (w - (ξ.val : ℤ)) := by omega
          rw [hcast]; exact dvd_sub h1 hw_p
        have hle := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp hpd)
        have := ξ.isLt; omega
    · by_cases hpd : p ∣ c.1
      · right
        have hpc2 : (p : ℤ) ∣ c.2 - (ξ.val : ℤ) := by
          have h1 : (p : ℤ) ∣ w - c.2 := dvd_trans (Int.ofNat_dvd.mpr hpd) hcdiv
          have heq : c.2 - (ξ.val : ℤ) = (w - (ξ.val : ℤ)) - (w - c.2) := by ring
          rw [heq]; exact dvd_sub hw_p h1
        have hmod_eq : c.2 % (p : ℤ) = (ξ.val : ℤ) := by
          obtain ⟨t, ht⟩ := hpc2
          have hc2 : c.2 = (ξ.val : ℤ) + (p : ℤ) * t := by linarith
          rw [hc2, Int.add_mul_emod_self_left]
          exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast ξ.isLt)
        refine ⟨(c.1 / p, c.2), Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcF, hpd, hcp, hmod_eq⟩, rfl⟩, ?_⟩
        have hst : c.1 / p ∣ M := by
          simpa [strip, hpd] using Finset.dvd_prod_of_mem strip hcF
        have h1 : ((c.1 / p : ℕ) : ℤ) ∣ w - c.2 :=
          dvd_trans (Int.ofNat_dvd.mpr (Nat.div_dvd_of_dvd hpd)) hcdiv
        have h2 : ((c.1 / p : ℕ) : ℤ) ∣ w - z := dvd_trans (Int.ofNat_dvd.mpr hst) hw_M
        have heq : z - c.2 = (w - c.2) - (w - z) := by ring
        rw [heq]; exact dvd_sub h1 h2
      · left
        refine ⟨c, Finset.mem_filter.mpr ⟨hcF, hpd⟩, ?_⟩
        have hst : c.1 ∣ M := by simpa [strip, hpd] using Finset.dvd_prod_of_mem strip hcF
        have h2 : (c.1 : ℤ) ∣ w - z := dvd_trans (Int.ofNat_dvd.mpr hst) hw_M
        have heq : z - c.2 = (w - c.2) - (w - z) := by ring
        rw [heq]; exact dvd_sub hcdiv h2
  have hBuniq : ∀ c ∈ B, ∀ d ∈ B, c.1 = d.1 → c = d := by
    intro c hcB d hdB hcd
    obtain ⟨hcF, hnd⟩ := Finset.mem_filter.mp hcB
    obtain ⟨hdF, _⟩ := Finset.mem_filter.mp hdB
    exact huniq c hcF d hdF hcd (fun h => hnd (h ▸ dvd_refl p))
  have hLuniq : ∀ ξ η : Fin p, ∀ c ∈ L ξ, ∀ d ∈ L η, c.1 = d.1 → ξ = η ∧ c = d := by
    intro ξ η c hcL d hdL hcd
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hcL
    obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.mp hdL
    obtain ⟨hc₀F, hpc₀, hc₀ne, hmodc₀⟩ := Finset.mem_filter.mp hc₀
    obtain ⟨hd₀F, hpd₀, hd₀ne, hmodd₀⟩ := Finset.mem_filter.mp hd₀
    dsimp only at hcd
    have heq_fst : c₀.1 = d₀.1 := by
      calc c₀.1 = p * (c₀.1 / p) := (Nat.mul_div_cancel' hpc₀).symm
        _ = p * (d₀.1 / p) := by rw [hcd]
        _ = d₀.1 := Nat.mul_div_cancel' hpd₀
    have heq0 : c₀ = d₀ := huniq c₀ hc₀F d₀ hd₀F heq_fst hc₀ne
    subst heq0
    exact ⟨Fin.ext (Int.ofNat.inj (hmodc₀.symm.trans hmodd₀)), rfl⟩
  -- Step 2: Constructive power-branch transformation with fresh odd prime `q`
  let crt : ℕ → ℕ → ℤ → ℤ → ℤ := fun m₁ m₂ r₁ r₂ =>
    r₁ * ((m₂ : ℤ) * Nat.gcdB m₁ m₂) + r₂ * ((m₁ : ℤ) * Nat.gcdA m₁ m₂)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp_pos : 0 < p := hp.pos
  let PB : ℕ := ∏ c ∈ B, c.1
  let PL : ℕ := ∏ ξ : Fin p, ∏ c ∈ L ξ, c.1
  let P : ℕ := 2 * p * PB * PL
  have hPB_pos : 0 < PB := Finset.prod_pos fun c hc => by have := (hB c hc).1; omega
  have hPL_pos : 0 < PL := Finset.prod_pos fun ξ _ =>
    Finset.prod_pos fun c hc => by have := (hL ξ c hc).1; omega
  have hP_pos : 0 < P := by positivity
  obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (P + 1)
  have hP_lt_q : P < q := by omega
  have hq3 : 3 ≤ q := by
    have h1 : 1 ≤ PB * PL := Nat.mul_pos hPB_pos hPL_pos
    have h2 : 2 * p ≤ P := by
      have : 2 * p * 1 ≤ 2 * p * (PB * PL) := Nat.mul_le_mul_left (2 * p) h1
      dsimp only [P]; linarith
    omega
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hqp : ¬ q ∣ p := by
    apply Nat.not_dvd_of_pos_of_lt hp_pos
    exact lt_of_le_of_lt (Nat.le_of_dvd hP_pos ⟨2 * PB * PL, by dsimp only [P]; ring⟩) hP_lt_q
  have hqB : ∀ c ∈ B, ¬ q ∣ c.1 := by
    intro c hc
    have hpos : 0 < c.1 := by have := (hB c hc).1; omega
    have hdvd : c.1 ∣ P := by
      have h1 : c.1 ∣ PB := Finset.dvd_prod_of_mem (fun x : ℕ × ℤ => x.1) hc
      dsimp only [P]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 (2 * p)) PL
    exact Nat.not_dvd_of_pos_of_lt hpos (lt_of_le_of_lt (Nat.le_of_dvd hP_pos hdvd) hP_lt_q)
  have hqL : ∀ ξ : Fin p, ∀ c ∈ L ξ, ¬ q ∣ c.1 := by
    intro ξ c hc
    have hpos : 0 < c.1 := by have := (hL ξ c hc).1; omega
    have hdvd : c.1 ∣ P := by
      have h1 : c.1 ∣ ∏ x ∈ L ξ, x.1 := Finset.dvd_prod_of_mem (fun x : ℕ × ℤ => x.1) hc
      have h2 : (∏ x ∈ L ξ, x.1) ∣ PL := Finset.dvd_prod_of_mem (fun η => ∏ x ∈ L η, x.1) (Finset.mem_univ ξ)
      dsimp only [P]; exact dvd_mul_of_dvd_right (dvd_trans h1 h2) (2 * p * PB)
    exact Nat.not_dvd_of_pos_of_lt hpos (lt_of_le_of_lt (Nat.le_of_dvd hP_pos hdvd) hP_lt_q)
  let C₁ : Finset (ℕ × ℤ) := B
  let C₂ : Finset (ℕ × ℤ) := (Finset.range (q - 1)).image fun (i : ℕ) => (p ^ (i + 1), ((p : ℤ) ^ i))
  let C₃ : Finset (ℕ × ℤ) :=
    (Finset.range (q - 1)).biUnion fun (i : ℕ) =>
      (Finset.univ.filter fun ξ : Fin p => 2 ≤ ξ.val).biUnion fun ξ =>
        (L ξ).image fun c =>
          (p ^ (i + 1) * c.1, crt (p ^ (i + 1)) c.1 ((ξ.val : ℤ) * ((p : ℤ) ^ i)) c.2)
  let C₄ : Finset (ℕ × ℤ) :=
    (Finset.range q).image fun (i : ℕ) => (p ^ i * q, crt (p ^ i) q 0 (i : ℤ))
  let C : Finset (ℕ × ℤ) := C₁ ∪ C₂ ∪ C₃ ∪ C₄
  have hC₁_props : ∀ x ∈ C₁, 1 < x.1 ∧ Odd x.1 ∧ ¬ p ∣ x.1 ∧ ¬ q ∣ x.1 := fun x hx =>
    ⟨(hB x hx).1, (hB x hx).2.1, (hB x hx).2.2, hqB x hx⟩
  have hC₂_props : ∀ x ∈ C₂, 1 < x.1 ∧ Odd x.1 ∧ p ∣ x.1 ∧ ¬ q ∣ x.1 ∧
      ∀ m : ℕ, 1 < m → ¬ p ∣ m → ¬ m ∣ x.1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨?_, hp_odd.pow, dvd_pow_self p (Nat.succ_ne_zero i),
      fun h => hqp (hq.dvd_of_dvd_pow h), ?_⟩
    · have hle : p ^ 1 ≤ p ^ (i + 1) := Nat.pow_le_pow_right hp_pos (by omega)
      rw [pow_one] at hle; omega
    · intro m hm1 hnpm hmd
      obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hr_eq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow (dvd_trans hrm hmd))
      exact hnpm (hr_eq ▸ hrm)
  have hC₃_props : ∀ x ∈ C₃, 1 < x.1 ∧ Odd x.1 ∧ p ∣ x.1 ∧ ¬ q ∣ x.1 ∧
      ∃ m : ℕ, 1 < m ∧ ¬ p ∣ m ∧ m ∣ x.1 := by
    intro x hx
    simp only [C₃, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image] at hx
    obtain ⟨i, _, ξ, _, c, hcL, rfl⟩ := hx
    obtain ⟨hc1, hcodd, hcp⟩ := hL ξ c hcL
    refine ⟨?_, hp_odd.pow.mul hcodd, dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero i)) c.1,
      ?_, c.1, hc1, hcp, dvd_mul_left c.1 _⟩
    · have hp1 : 1 ≤ p ^ (i + 1) := Nat.one_le_pow _ _ hp_pos; nlinarith
    · intro hqd
      rcases hq.dvd_mul.mp hqd with h1 | h2
      · exact hqp (hq.dvd_of_dvd_pow h1)
      · exact hqL ξ c hcL h2
  have hC₄_props : ∀ x ∈ C₄, 1 < x.1 ∧ Odd x.1 ∧ q ∣ x.1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨?_, hp_odd.pow.mul hq_odd, dvd_mul_left q _⟩
    have hp1 : 1 ≤ p ^ i := Nat.one_le_pow _ _ hp_pos; nlinarith
  have hC_uniq : ∀ x ∈ C, ∀ y ∈ C, x.1 = y.1 → x = y := by
    intro x hx y hy hxy
    simp only [C, Finset.mem_union] at hx hy
    rcases hx with ((hx1 | hx2) | hx3) | hx4 <;> rcases hy with ((hy1 | hy2) | hy3) | hy4
    · exact hBuniq x hx1 y hy1 hxy
    · exact absurd (hxy ▸ (hC₂_props y hy2).2.2.1) (hC₁_props x hx1).2.2.1
    · exact absurd (hxy ▸ (hC₃_props y hy3).2.2.1) (hC₁_props x hx1).2.2.1
    · exact absurd (hxy ▸ (hC₄_props y hy4).2.2) (hC₁_props x hx1).2.2.2
    · exact absurd (hxy.symm ▸ (hC₂_props x hx2).2.2.1) (hC₁_props y hy1).2.2.1
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy2
      have hij : i + 1 = j + 1 := Nat.pow_right_injective (by omega : 2 ≤ p) hxy
      have : i = j := by omega
      subst this; rfl
    · obtain ⟨m, hm1, hnpm, hmd⟩ := (hC₃_props y hy3).2.2.2.2
      exact absurd (hxy.symm ▸ hmd) ((hC₂_props x hx2).2.2.2.2 m hm1 hnpm)
    · exact absurd (hxy ▸ (hC₄_props y hy4).2.2) (hC₂_props x hx2).2.2.2.1
    · exact absurd (hxy.symm ▸ (hC₃_props x hx3).2.2.1) (hC₁_props y hy1).2.2.1
    · obtain ⟨m, hm1, hnpm, hmd⟩ := (hC₃_props x hx3).2.2.2.2
      exact absurd (hxy ▸ hmd) ((hC₂_props y hy2).2.2.2.2 m hm1 hnpm)
    · simp only [C₃, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image] at hx3 hy3
      obtain ⟨i, _, ξ, _, c, hcL, rfl⟩ := hx3
      obtain ⟨j, _, η, _, d, hdL, rfl⟩ := hy3
      obtain ⟨hij, hcd_fst⟩ := pow_mul_eq_imp hp (hL ξ c hcL).2.2 (hL η d hdL).2.2 hxy
      have hij' : i = j := by omega
      obtain ⟨hξη, hcd⟩ := hLuniq ξ η c hcL d hdL hcd_fst
      subst hij' hξη hcd; rfl
    · exact absurd (hxy ▸ (hC₄_props y hy4).2.2) (hC₃_props x hx3).2.2.2.1
    · exact absurd (hxy.symm ▸ (hC₄_props x hx4).2.2) (hC₁_props y hy1).2.2.2
    · exact absurd (hxy.symm ▸ (hC₄_props x hx4).2.2) (hC₂_props y hy2).2.2.2.1
    · exact absurd (hxy.symm ▸ (hC₄_props x hx4).2.2) (hC₃_props y hy3).2.2.2.1
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx4
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy4
      have hij : i = j := Nat.pow_right_injective (by omega : 2 ≤ p) (Nat.mul_right_cancel hq.pos hxy)
      subst hij; rfl
  have hC_cov : ∀ z : ℤ, ∃ x ∈ C, (x.1 : ℤ) ∣ z - x.2 := by
    intro z
    by_cases hdiv : ((p ^ (q - 1) : ℕ) : ℤ) ∣ z
    · have hq_pos_z : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
      have hrem_nn : 0 ≤ z % (q : ℤ) := Int.emod_nonneg z hq_pos_z.ne'
      have hrem_lt : z % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos z hq_pos_z
      let i : ℕ := (z % (q : ℤ)).toNat
      have hi_cast : (i : ℤ) = z % (q : ℤ) := Int.toNat_of_nonneg hrem_nn
      have hi_lt : i < q := by omega
      have hcop : Nat.Coprime (p ^ i) q := (hq.coprime_iff_not_dvd.mpr hqp).symm.pow_left i
      have h1 : ((p ^ i : ℕ) : ℤ) ∣ z - 0 := by
        rw [sub_zero]; exact dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega : i ≤ q - 1))) hdiv
      have h2 : (q : ℤ) ∣ z - (i : ℤ) := by
        rw [hi_cast]; exact ⟨z / (q : ℤ), by linarith [Int.emod_add_mul_ediv z (q : ℤ)]⟩
      refine ⟨(p ^ i * q, crt (p ^ i) q 0 (i : ℤ)), ?_, crt_combine hcop h1 h2⟩
      simp only [C, C₄, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      exact Or.inr ⟨i, hi_lt, rfl⟩
    · obtain ⟨i, hi_lt, hpi_dvd, hpi1_ndvd⟩ := exists_max_pow_dvd (q - 1) z hdiv
      obtain ⟨t, ht⟩ := hpi_dvd
      have hpt_ndvd : ¬ (p : ℤ) ∣ t := by
        intro ⟨s, hs⟩
        apply hpi1_ndvd
        exact ⟨s, by rw [ht, hs, pow_succ, Nat.cast_mul]; ring⟩
      have hp_pos_z : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
      have hrem_nn : 0 ≤ t % (p : ℤ) := Int.emod_nonneg t hp_pos_z.ne'
      have hrem_lt : t % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos t hp_pos_z
      let r : ℕ := (t % (p : ℤ)).toNat
      have hr_cast : (r : ℤ) = t % (p : ℤ) := Int.toNat_of_nonneg hrem_nn
      have hr_lt : r < p := by omega
      have hr_pos : 0 < r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        exact hpt_ndvd (Int.dvd_of_emod_eq_zero (by rw [← hr_cast, hr0]; rfl))
      have hdiv_r : ((p ^ (i + 1) : ℕ) : ℤ) ∣ z - (r : ℤ) * ((p ^ i : ℕ) : ℤ) := by
        refine ⟨t / (p : ℤ), ?_⟩
        have htr : t = (r : ℤ) + (p : ℤ) * (t / (p : ℤ)) := by
          rw [hr_cast]; linarith [Int.emod_add_mul_ediv t (p : ℤ)]
        calc z - (r : ℤ) * ((p ^ i : ℕ) : ℤ)
            = ((p ^ i : ℕ) : ℤ) * (t - (r : ℤ)) := by rw [ht]; ring
          _ = ((p ^ i : ℕ) : ℤ) * ((p : ℤ) * (t / (p : ℤ))) := by congr 1; linarith
          _ = ((p ^ (i + 1) : ℕ) : ℤ) * (t / (p : ℤ)) := by rw [pow_succ]; push_cast; ring
      by_cases hr1 : r = 1
      · refine ⟨(p ^ (i + 1), ((p : ℤ) ^ i)), ?_, ?_⟩
        · simp only [C, C₂, Finset.mem_union, Finset.mem_image, Finset.mem_range]
          exact Or.inl (Or.inl (Or.inr ⟨i, hi_lt, rfl⟩))
        · simpa [hr1, Nat.cast_pow] using hdiv_r
      · let ξ : Fin p := ⟨r, hr_lt⟩
        have hξ2 : 2 ≤ ξ.val := by dsimp only [ξ]; omega
        rcases hfiber ξ hξ2 z with ⟨c, hcB, hcdiv⟩ | ⟨c, hcL, hcdiv⟩
        · refine ⟨c, ?_, hcdiv⟩
          simp only [C, C₁, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl hcB))
        · have hcop : Nat.Coprime (p ^ (i + 1)) c.1 :=
            (hp.coprime_iff_not_dvd.mpr (hL ξ c hcL).2.2).pow_left (i + 1)
          have hdiv_ξ : ((p ^ (i + 1) : ℕ) : ℤ) ∣ z - (ξ.val : ℤ) * ((p : ℤ) ^ i) := by
            simpa [ξ, Nat.cast_pow] using hdiv_r
          refine ⟨(p ^ (i + 1) * c.1, crt (p ^ (i + 1)) c.1 ((ξ.val : ℤ) * ((p : ℤ) ^ i)) c.2),
            ?_, crt_combine hcop hdiv_ξ hcdiv⟩
          simp only [C, C₃, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
            Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact Or.inl (Or.inr ⟨i, hi_lt, ξ, hξ2, c, hcL, rfl⟩)
  -- Step 3: Build `StrictCoveringSystem ℤ`
  let S : Finset ℕ := C.image Prod.fst
  let a : ℕ → ℤ := fun d => if h : ∃ r : ℤ, (d, r) ∈ C then h.choose else 0
  apply integer_cover S a
  · intro d hd
    obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hd
    simp only [C, Finset.mem_union] at hxC
    rcases hxC with ((h1 | h2) | h3) | h4
    · exact ⟨(hC₁_props x h1).1, (hC₁_props x h1).2.1⟩
    · exact ⟨(hC₂_props x h2).1, (hC₂_props x h2).2.1⟩
    · exact ⟨(hC₃_props x h3).1, (hC₃_props x h3).2.1⟩
    · exact ⟨(hC₄_props x h4).1, (hC₄_props x h4).2.1⟩
  · intro z
    obtain ⟨x, hxC, hxdiv⟩ := hC_cov z
    refine ⟨x.1, Finset.mem_image_of_mem Prod.fst hxC, ?_⟩
    have hex : ∃ r : ℤ, (x.1, r) ∈ C := ⟨x.2, hxC⟩
    have ha_eq : a x.1 = x.2 := by
      dsimp only [a]; rw [dif_pos hex]
      exact congrArg Prod.snd (hC_uniq (x.1, hex.choose) hex.choose_spec x hxC rfl)
    rw [ha_eq]; exact hxdiv

end OMA.R_Erdos7_erdos_7_R4
