import OMAReductions.R_Kourovka_1_40_kourovka_1_40_R1

-- Reduction Kourovka.1.40.kourovka_1_40.R1.H2.R1 of step Kourovka.1.40.kourovka_1_40.R1.H2
-- Credit: @Carson1903

/-!
# Reduction of Kemkhadze's problem (Kourovka 1.40) beyond central intersection

We prove inside this reduction:
1. Every iterated commutator `[x, _m y]` in `G = H ⊔ K` eventually enters `H ⊓ K`, using that
   `G ⧸ H` and `G ⧸ K` are homomorphic images of the Engel groups `K` and `H`.
2. Whenever `H ⊓ K` is nilpotent (generalizing the central case of `R1.H1`), `G` is an Engel
   group. On each successive quotient `L_j / L_{j+1}` of the lower central series of `H ⊓ K`,
   `⁅h, k⁆ ∈ H ⊓ K` acts trivially by conjugation, so `⁅·, h⁆` and `⁅·, k⁆` commute on the
   abelian normal section and a direct induction on `r + s` kills `engelCommutator z (h * k) (r + s)`.
3. Restricting to `T = closure {h, k, z}` reduces the remaining step to three-generator groups
   with non-nilpotent intersection, split into solvable (`H1`, accessible via Gruenberg's theorem)
   and non-solvable (`H2`, the open core).
-/

namespace OMA.R_Kourovka_1_40_kourovka_1_40_R1_H2_R1

open Kourovka.«1.40» Subgroup
open scoped commutatorElement

/-- Three-generator reduction when the intersection is solvable and non-nilpotent. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G),
    H.Normal → K.Normal → IsEngelGroup H → IsEngelGroup K →
    ∀ h ∈ H, ∀ k ∈ K, ∀ z ∈ H ⊓ K,
      Subgroup.closure ({h, k, z} : Set G) = ⊤ →
      ¬ Group.IsNilpotent (H ⊓ K : Subgroup G) →
      Group.IsSolvable (H ⊓ K : Subgroup G) →
      ∃ n : ℕ, engelCommutator z (h * k) n = 1

/-- Three-generator reduction when the intersection is non-solvable. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G),
    H.Normal → K.Normal → IsEngelGroup H → IsEngelGroup K →
    ∀ h ∈ H, ∀ k ∈ K, ∀ z ∈ H ⊓ K,
      Subgroup.closure ({h, k, z} : Set G) = ⊤ →
      ¬ Group.IsSolvable (H ⊓ K : Subgroup G) →
      ∃ n : ℕ, engelCommutator z (h * k) n = 1

section Helpers

variable {G : Type*} [Group G]

private lemma engelCommutator_add (x y : G) (m n : ℕ) :
    engelCommutator x y (m + n) = engelCommutator (engelCommutator x y m) y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, engelCommutator, ih, engelCommutator]

private lemma one_comm (y : G) : ⁅(1 : G), y⁆ = 1 := by
  simp [commutatorElement_def]

private lemma engelCommutator_succ_left (x y : G) (n : ℕ) :
    engelCommutator x y (n + 1) = engelCommutator ⁅x, y⁆ y n := by
  rw [show n + 1 = 1 + n by omega, engelCommutator_add]
  rfl

private lemma engelCommutator_one (y : G) (n : ℕ) :
    engelCommutator (1 : G) y n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [engelCommutator, ih, one_comm]

private lemma engelCommutator_map {H : Type*} [Group H] (f : G →* H) (x y : G) (n : ℕ) :
    f (engelCommutator x y n) = engelCommutator (f x) (f y) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [engelCommutator, engelCommutator, map_commutatorElement, ih]

private lemma engelCommutator_mem_normal (N : Subgroup G) [hN : N.Normal]
    {x : G} (hx : x ∈ N) (y : G) (n : ℕ) :
    engelCommutator x y n ∈ N := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [engelCommutator, commutatorElement_def]
    have h2 : engelCommutator x y n * (y * (engelCommutator x y n)⁻¹ * y⁻¹) =
        engelCommutator x y n * y * (engelCommutator x y n)⁻¹ * y⁻¹ := by group
    rw [← h2]
    exact N.mul_mem ih (hN.conj_mem _ (N.inv_mem ih) y)

private lemma isEngelGroup_of_surjective {H : Type*} [Group H] (f : G →* H)
    (hf : Function.Surjective f) (hG : IsEngelGroup G) : IsEngelGroup H := by
  intro y x
  obtain ⟨y', rfl⟩ := hf y
  obtain ⟨x', rfl⟩ := hf x
  obtain ⟨n, hn⟩ := hG y' x'
  refine ⟨n, ?_⟩
  rw [← engelCommutator_map, hn, map_one]

private lemma quotient_engel_of_sup_top (H K : Subgroup G) [H.Normal]
    (hKE : IsEngelGroup K) (hsup : H ⊔ K = ⊤) : IsEngelGroup (G ⧸ H) := by
  refine isEngelGroup_of_surjective ((QuotientGroup.mk' H).comp K.subtype) ?_ hKE
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
  have hg : g ∈ H ⊔ K := by rw [hsup]; exact Subgroup.mem_top g
  obtain ⟨h, hh, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
  refine ⟨⟨k, hk⟩, ?_⟩
  change QuotientGroup.mk' H k = QuotientGroup.mk' H (h * k)
  simp only [map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff h).mpr hh, one_mul]

private lemma enter_intersection (H K : Subgroup G) [H.Normal] [K.Normal]
    (hHE : IsEngelGroup H) (hKE : IsEngelGroup K) (hsup : H ⊔ K = ⊤) (x y : G) :
    ∃ m : ℕ, engelCommutator x y m ∈ H ⊓ K := by
  have hQH : IsEngelGroup (G ⧸ H) := quotient_engel_of_sup_top H K hKE hsup
  have hQK : IsEngelGroup (G ⧸ K) := quotient_engel_of_sup_top K H hHE (by rw [sup_comm, hsup])
  obtain ⟨m₁, hm₁⟩ := hQH (QuotientGroup.mk' H y) (QuotientGroup.mk' H x)
  rw [← engelCommutator_map, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hm₁
  obtain ⟨m₂, hm₂⟩ := hQK (QuotientGroup.mk' K y) (QuotientGroup.mk' K (engelCommutator x y m₁))
  rw [← engelCommutator_map, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hm₂
  refine ⟨m₁ + m₂, ?_⟩
  rw [engelCommutator_add]
  exact ⟨engelCommutator_mem_normal H hm₁ y m₂, hm₂⟩

private lemma comm_mul_of_abelian_normal (N : Subgroup G) [hN : N.Normal]
    (hab : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a)
    {a b : G} (ha : a ∈ N) (hb : b ∈ N) (g : G) :
    ⁅a * b, g⁆ = ⁅a, g⁆ * ⁅b, g⁆ := by
  have hbg : ⁅b, g⁆ ∈ N := by
    simpa [engelCommutator] using engelCommutator_mem_normal N hb g 1
  have hga : g * a⁻¹ * g⁻¹ ∈ N := hN.conj_mem _ (N.inv_mem ha) g
  have hcomm : ⁅b, g⁆ * (g * a⁻¹ * g⁻¹) = (g * a⁻¹ * g⁻¹) * ⁅b, g⁆ := hab _ hbg _ hga
  calc
    ⁅a * b, g⁆ = a * (⁅b, g⁆ * (g * a⁻¹ * g⁻¹)) := by
      simp only [commutatorElement_def]; group
    _ = a * ((g * a⁻¹ * g⁻¹) * ⁅b, g⁆) := by rw [hcomm]
    _ = ⁅a, g⁆ * ⁅b, g⁆ := by
      simp only [commutatorElement_def]; group

private lemma engelCommutator_mul_of_abelian_normal (N : Subgroup G) [N.Normal]
    (hab : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a)
    {a b : G} (ha : a ∈ N) (hb : b ∈ N) (g : G) (n : ℕ) :
    engelCommutator (a * b) g n = engelCommutator a g n * engelCommutator b g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [engelCommutator, ih, comm_mul_of_abelian_normal N hab
      (engelCommutator_mem_normal N ha g n) (engelCommutator_mem_normal N hb g n) g]
    rfl

private lemma conj_comm_of_comm_central (N : Subgroup G) [hN : N.Normal]
    {h k : G} (hcent : ∀ a ∈ N, a * ⁅h, k⁆ = ⁅h, k⁆ * a) {a : G} (ha : a ∈ N) :
    h * (k * a * k⁻¹) * h⁻¹ = k * (h * a * h⁻¹) * k⁻¹ := by
  have hmem : (k * h) * a * (k * h)⁻¹ ∈ N := hN.conj_mem _ ha (k * h)
  have hc := hcent _ hmem
  have hhk : h * k = ⁅h, k⁆ * (k * h) := by
    simp only [commutatorElement_def]; group
  calc
    h * (k * a * k⁻¹) * h⁻¹ = (h * k) * a * (h * k)⁻¹ := by group
    _ = ⁅h, k⁆ * ((k * h) * a * (k * h)⁻¹) * ⁅h, k⁆⁻¹ := by rw [hhk]; group
    _ = ((k * h) * a * (k * h)⁻¹) * ⁅h, k⁆ * ⁅h, k⁆⁻¹ := by rw [← hc]
    _ = k * (h * a * h⁻¹) * k⁻¹ := by group

private lemma comm_conj_of_comm_central (N : Subgroup G) [hN : N.Normal]
    {h k : G} (hcent : ∀ a ∈ N, a * ⁅h, k⁆ = ⁅h, k⁆ * a) {a : G} (ha : a ∈ N) :
    ⁅h * a * h⁻¹, k⁆ = h * ⁅a, k⁆ * h⁻¹ := by
  have hcj := conj_comm_of_comm_central N hcent (N.inv_mem ha)
  calc
    ⁅h * a * h⁻¹, k⁆ = (h * a * h⁻¹) * (k * (h * a⁻¹ * h⁻¹) * k⁻¹) := by
      simp only [commutatorElement_def]; group
    _ = (h * a * h⁻¹) * (h * (k * a⁻¹ * k⁻¹) * h⁻¹) := by rw [← hcj]
    _ = h * ⁅a, k⁆ * h⁻¹ := by
      simp only [commutatorElement_def]; group

private lemma comm_swap_of_abelian_central (N : Subgroup G) [hN : N.Normal]
    (hab : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a)
    {h k : G} (hcent : ∀ a ∈ N, a * ⁅h, k⁆ = ⁅h, k⁆ * a) {a : G} (ha : a ∈ N) :
    ⁅⁅a, h⁆, k⁆ = ⁅⁅a, k⁆, h⁆ := by
  have h1 : h * a⁻¹ * h⁻¹ ∈ N := hN.conj_mem _ (N.inv_mem ha) h
  have h2 : k * a⁻¹ * k⁻¹ ∈ N := hN.conj_mem _ (N.inv_mem ha) k
  have h3 : k * (h * a * h⁻¹) * k⁻¹ = h * (k * a * k⁻¹) * h⁻¹ :=
    (conj_comm_of_comm_central N hcent ha).symm
  have hak : ⁅a, k⁆⁻¹ = a⁻¹ * (k * a * k⁻¹) := by
    have hk : k * a * k⁻¹ ∈ N := hN.conj_mem _ ha k
    have hc := hab _ (N.inv_mem ha) _ hk
    calc
      ⁅a, k⁆⁻¹ = (k * a * k⁻¹) * a⁻¹ := by simp only [commutatorElement_def]; group
      _ = a⁻¹ * (k * a * k⁻¹) := hc.symm
  calc
    ⁅⁅a, h⁆, k⁆ = ⁅a * (h * a⁻¹ * h⁻¹), k⁆ := by simp only [commutatorElement_def]; group
    _ = ⁅a, k⁆ * ⁅h * a⁻¹ * h⁻¹, k⁆ := comm_mul_of_abelian_normal N hab ha h1 k
    _ = ⁅a, k⁆ * ((h * a⁻¹ * h⁻¹) * (k * (h * a * h⁻¹) * k⁻¹)) := by
      simp only [commutatorElement_def]; group
    _ = ⁅a, k⁆ * ((h * a⁻¹ * h⁻¹) * (h * (k * a * k⁻¹) * h⁻¹)) := by rw [h3]
    _ = ⁅a, k⁆ * (h * (a⁻¹ * (k * a * k⁻¹)) * h⁻¹) := by group
    _ = ⁅a, k⁆ * (h * ⁅a, k⁆⁻¹ * h⁻¹) := by rw [← hak]
    _ = ⁅⁅a, k⁆, h⁆ := by simp only [commutatorElement_def]; group

private lemma engelCommutator_comm_swap (N : Subgroup G) [hN : N.Normal]
    (hab : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a)
    {h k : G} (hcent : ∀ a ∈ N, a * ⁅h, k⁆ = ⁅h, k⁆ * a) {a : G} (ha : a ∈ N) (n : ℕ) :
    engelCommutator ⁅a, h⁆ k n = ⁅engelCommutator a k n, h⁆ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [engelCommutator, ih, comm_swap_of_abelian_central N hab hcent
      (engelCommutator_mem_normal N ha k n), engelCommutator]

private lemma engelCommutator_conj_same (h a : G) (n : ℕ) :
    engelCommutator (h * a * h⁻¹) h n = h * engelCommutator a h n * h⁻¹ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [engelCommutator, ih, engelCommutator]
    simp only [commutatorElement_def]
    group

private lemma engelCommutator_conj_other (N : Subgroup G) [hN : N.Normal]
    {h k : G} (hcent : ∀ a ∈ N, a * ⁅h, k⁆ = ⁅h, k⁆ * a) {a : G} (ha : a ∈ N) (n : ℕ) :
    engelCommutator (h * a * h⁻¹) k n = h * engelCommutator a k n * h⁻¹ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [engelCommutator, ih, comm_conj_of_comm_central N hcent
      (engelCommutator_mem_normal N ha k n), engelCommutator]

private lemma comm_mul_right_split (a h k : G) :
    ⁅a, h * k⁆ = ⁅a, h⁆ * (h * ⁅a, k⁆ * h⁻¹) := by
  simp only [commutatorElement_def]
  group

private lemma abelian_central_action_engel_aux (N : Subgroup G) [hN : N.Normal]
    (hab : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a)
    {h k : G} (hcent : ∀ a ∈ N, a * ⁅h, k⁆ = ⁅h, k⁆ * a) :
    ∀ s : ℕ, ∀ r t : ℕ, r + t = s → ∀ z ∈ N,
      engelCommutator z h r = 1 → engelCommutator z k t = 1 →
      engelCommutator z (h * k) s = 1 := by
  intro s
  induction s with
  | zero =>
    intro r t hrt z _ hr _
    have hr0 : r = 0 := by omega
    subst hr0
    simpa [engelCommutator] using hr
  | succ s ih =>
    intro r t hrt z hz hr ht
    rcases r with _ | r
    · simp [engelCommutator] at hr
      rw [hr, engelCommutator_one]
    · rcases t with _ | t
      · simp [engelCommutator] at ht
        rw [ht, engelCommutator_one]
      · have hzh : ⁅z, h⁆ ∈ N := by
          simpa [engelCommutator] using engelCommutator_mem_normal N hz h 1
        have hzk : ⁅z, k⁆ ∈ N := by
          simpa [engelCommutator] using engelCommutator_mem_normal N hz k 1
        have hzk' : h * ⁅z, k⁆ * h⁻¹ ∈ N := hN.conj_mem _ hzk h
        have h1 : engelCommutator ⁅z, h⁆ h r = 1 := by
          rw [← engelCommutator_succ_left]
          exact hr
        have h2 : engelCommutator ⁅z, h⁆ k (t + 1) = 1 := by
          rw [engelCommutator_comm_swap N hab hcent hz (t + 1), ht, one_comm]
        have h3 : engelCommutator (h * ⁅z, k⁆ * h⁻¹) h (r + 1) = 1 := by
          rw [engelCommutator_conj_same]
          have hcent' : ∀ a ∈ N, a * ⁅k, h⁆ = ⁅k, h⁆ * a := by
            intro a ha
            have hinv : ⁅k, h⁆ = ⁅h, k⁆⁻¹ := by simp only [commutatorElement_def]; group
            rw [hinv]
            have hc := hcent a ha
            calc
              a * ⁅h, k⁆⁻¹ = ⁅h, k⁆⁻¹ * (⁅h, k⁆ * a) * ⁅h, k⁆⁻¹ := by group
              _ = ⁅h, k⁆⁻¹ * (a * ⁅h, k⁆) * ⁅h, k⁆⁻¹ := by rw [← hc]
              _ = ⁅h, k⁆⁻¹ * a := by group
          rw [engelCommutator_comm_swap N hab hcent' hz (r + 1), hr, one_comm]
          group
        have h4 : engelCommutator (h * ⁅z, k⁆ * h⁻¹) k t = 1 := by
          rw [engelCommutator_conj_other N hcent hzk t, ← engelCommutator_succ_left, ht]
          group
        rw [engelCommutator_succ_left, comm_mul_right_split,
          engelCommutator_mul_of_abelian_normal N hab hzh hzk' (h * k) s,
          ih r (t + 1) (by omega) ⁅z, h⁆ hzh h1 h2,
          ih (r + 1) t (by omega) (h * ⁅z, k⁆ * h⁻¹) hzk' h3 h4, one_mul]

private lemma lcs_normal_in_ambient (I : Subgroup G) [I.Normal] :
    ∀ j : ℕ, (I.lowerCentralSeries j).Normal
  | 0 => by
    rw [Subgroup.lowerCentralSeries_zero]
    infer_instance
  | j + 1 => by
    rw [Subgroup.lowerCentralSeries_succ]
    have := lcs_normal_in_ambient I j
    infer_instance

private lemma lcs_step_engel (H K : Subgroup G) [hH : H.Normal] [hK : K.Normal]
    (hHE : IsEngelGroup H) (hKE : IsEngelGroup K)
    {h k : G} (hh : h ∈ H) (hk : k ∈ K) (j : ℕ)
    {z : G} (hz : z ∈ (H ⊓ K).lowerCentralSeries j) :
    ∃ n : ℕ, engelCommutator z (h * k) n ∈ (H ⊓ K).lowerCentralSeries (j + 1) := by
  let I : Subgroup G := H ⊓ K
  have : I.Normal := inferInstance
  let L : Subgroup G := I.lowerCentralSeries j
  let M : Subgroup G := I.lowerCentralSeries (j + 1)
  have hL : L.Normal := lcs_normal_in_ambient I j
  have : M.Normal := lcs_normal_in_ambient I (j + 1)
  let q : G →* G ⧸ M := QuotientGroup.mk' M
  let N : Subgroup (G ⧸ M) := L.map q
  have : N.Normal := ⟨by
    rintro _ ⟨x, hx, rfl⟩ g
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M g
    exact ⟨y * x * y⁻¹, hL.conj_mem _ hx y, by simp only [q, map_mul, map_inv, QuotientGroup.mk'_apply]⟩⟩
  have hLI : L ≤ I := Subgroup.lowerCentralSeries_le_self I j
  have hcomm_LM : ∀ x ∈ L, ∀ y ∈ I, ⁅x, y⁆ ∈ M := by
    intro x hx y hy
    change ⁅x, y⁆ ∈ I.lowerCentralSeries (j + 1)
    rw [Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator hx hy
  have hab : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxy : ⁅x, y⁆ ∈ M := hcomm_LM x hx y (hLI hy)
    have hq : q ⁅x, y⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hxy
    rw [map_commutatorElement, commutatorElement_def] at hq
    calc
      q x * q y = (q x * q y * (q x)⁻¹ * (q y)⁻¹) * (q y * q x) := by group
      _ = 1 * (q y * q x) := by rw [hq]
      _ = q y * q x := one_mul _
  have hhkI : ⁅h, k⁆ ∈ I := by
    refine ⟨?_, ?_⟩
    · rw [commutatorElement_def]
      have : h * (k * h⁻¹ * k⁻¹) ∈ H := H.mul_mem hh (hH.conj_mem _ (H.inv_mem hh) k)
      simpa [mul_assoc] using this
    · rw [commutatorElement_def]
      have : (h * k * h⁻¹) * k⁻¹ ∈ K := K.mul_mem (hK.conj_mem _ hk h) (K.inv_mem hk)
      simpa [mul_assoc] using this
  have hcent : ∀ a ∈ N, a * ⁅q h, q k⁆ = ⁅q h, q k⁆ * a := by
    rintro _ ⟨x, hx, rfl⟩
    have hxc : ⁅x, ⁅h, k⁆⁆ ∈ M := hcomm_LM x hx ⁅h, k⁆ hhkI
    have hq : q ⁅x, ⁅h, k⁆⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hxc
    rw [map_commutatorElement, map_commutatorElement, commutatorElement_def] at hq
    calc
      q x * ⁅q h, q k⁆ = (q x * ⁅q h, q k⁆ * (q x)⁻¹ * ⁅q h, q k⁆⁻¹) * (⁅q h, q k⁆ * q x) := by group
      _ = 1 * (⁅q h, q k⁆ * q x) := by rw [hq]
      _ = ⁅q h, q k⁆ * q x := one_mul _
  have hzI : z ∈ I := hLI hz
  obtain ⟨r, hr⟩ := hHE ⟨h, hh⟩ ⟨z, hzI.1⟩
  have hrG : engelCommutator z h r = 1 := by
    have := engelCommutator_map H.subtype ⟨z, hzI.1⟩ ⟨h, hh⟩ r
    simpa [hr] using this.symm
  obtain ⟨t, ht⟩ := hKE ⟨k, hk⟩ ⟨z, hzI.2⟩
  have htG : engelCommutator z k t = 1 := by
    have := engelCommutator_map K.subtype ⟨z, hzI.2⟩ ⟨k, hk⟩ t
    simpa [ht] using this.symm
  have hrQ : engelCommutator (q z) (q h) r = 1 := by
    rw [← engelCommutator_map, hrG, map_one]
  have htQ : engelCommutator (q z) (q k) t = 1 := by
    rw [← engelCommutator_map, htG, map_one]
  have hmain := abelian_central_action_engel_aux N hab hcent (r + t) r t rfl
    (q z) ⟨z, hz, rfl⟩ hrQ htQ
  refine ⟨r + t, ?_⟩
  rw [← map_mul, ← engelCommutator_map] at hmain
  change QuotientGroup.mk (engelCommutator z (h * k) (r + t)) = (1 : G ⧸ M) at hmain
  exact (QuotientGroup.eq_one_iff _).mp hmain

private lemma nilpotent_intersection (H K : Subgroup G) [H.Normal] [K.Normal]
    (hHE : IsEngelGroup H) (hKE : IsEngelGroup K) (hsup : H ⊔ K = ⊤)
    (hnil : Group.IsNilpotent (H ⊓ K : Subgroup G)) : IsEngelGroup G := by
  intro y x
  have hy : y ∈ H ⊔ K := by rw [hsup]; exact Subgroup.mem_top y
  obtain ⟨h, hh, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hy
  have hreach : ∀ j : ℕ, ∃ m : ℕ, engelCommutator x (h * k) m ∈ (H ⊓ K).lowerCentralSeries j := by
    intro j
    induction j with
    | zero =>
      rw [Subgroup.lowerCentralSeries_zero]
      exact enter_intersection H K hHE hKE hsup x (h * k)
    | succ j ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨n, hn⟩ := lcs_step_engel H K hHE hKE hh hk j hm
      exact ⟨m + n, by rw [engelCommutator_add]; exact hn⟩
  obtain ⟨c, hc⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries (H ⊓ K)).mp hnil
  obtain ⟨m, hm⟩ := hreach c
  rw [hc, Subgroup.mem_bot] at hm
  exact ⟨m, hm⟩

private lemma restrict_engel (H T : Subgroup G) (hHE : IsEngelGroup H) :
    IsEngelGroup (H.comap T.subtype) := by
  let f : H.comap T.subtype →* H :=
    (T.subtype.comp (H.comap T.subtype).subtype).codRestrict H (fun x => x.property)
  intro y x
  obtain ⟨n, hn⟩ := hHE (f y) (f x)
  have hf : f (engelCommutator x y n) = f 1 := by
    rw [engelCommutator_map, hn, map_one]
  exact ⟨n, Subtype.ext (Subtype.ext (congrArg (fun v : H => (v : G)) hf))⟩

end Helpers

theorem main : H1 → H2 → OMA.R_Kourovka_1_40_kourovka_1_40_R1.H2 := by
  intro h1 h2 G _ H K hH hK hHE hKE hsup _ y x
  obtain ⟨m, hm⟩ := enter_intersection H K hHE hKE hsup x y
  have hy : y ∈ H ⊔ K := by rw [hsup]; exact Subgroup.mem_top y
  obtain ⟨h, hh, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hy
  let z : G := engelCommutator x (h * k) m
  have hz : z ∈ H ⊓ K := hm
  let s : Set G := {h, k, z}
  let T : Subgroup G := Subgroup.closure s
  let u : T := ⟨h, Subgroup.subset_closure (by simp [s])⟩
  let v : T := ⟨k, Subgroup.subset_closure (by simp [s])⟩
  let w : T := ⟨z, Subgroup.subset_closure (by simp [s])⟩
  let A : Subgroup T := H.comap T.subtype
  let B : Subgroup T := K.comap T.subtype
  have : A.Normal := inferInstance
  have : B.Normal := inferInstance
  have hu : u ∈ A := hh
  have hv : v ∈ B := hk
  have hw : w ∈ A ⊓ B := hz
  have hgen : Subgroup.closure ({u, v, w} : Set T) = ⊤ := by
    apply top_unique
    intro t _
    have ht : (t : G) ∈ Subgroup.closure s := t.property
    refine Subgroup.closure_induction (p := fun g hg => (⟨g, hg⟩ : T) ∈ Subgroup.closure ({u, v, w} : Set T))
      ?_ ?_ ?_ ?_ ht
    · intro g hg
      rcases (show g = h ∨ g = k ∨ g = z by simpa [s] using hg) with rfl | rfl | rfl
      · exact Subgroup.subset_closure (by simp [u])
      · exact Subgroup.subset_closure (by simp [v])
      · exact Subgroup.subset_closure (by simp [w])
    · exact Subgroup.one_mem _
    · intro a b ha hb iha ihb
      exact Subgroup.mul_mem _ iha ihb
    · intro a ha iha
      exact Subgroup.inv_mem _ iha
  have hAsupB : A ⊔ B = ⊤ := by
    apply top_unique
    rw [← hgen, Subgroup.closure_le]
    intro t ht
    rcases (show t = u ∨ t = v ∨ t = w by simpa using ht) with rfl | rfl | rfl
    · exact Subgroup.mem_sup_left hu
    · exact Subgroup.mem_sup_right hv
    · exact Subgroup.mem_sup_left hw.1
  have hAE : IsEngelGroup A := restrict_engel H T hHE
  have hBE : IsEngelGroup B := restrict_engel K T hKE
  have hinside : ∃ n : ℕ, engelCommutator w (u * v) n = 1 := by
    by_cases hnil : Group.IsNilpotent (A ⊓ B : Subgroup T)
    · exact nilpotent_intersection A B hAE hBE hAsupB hnil (u * v) w
    · by_cases hsol : Group.IsSolvable (A ⊓ B : Subgroup T)
      · exact h1 T A B inferInstance inferInstance hAE hBE u hu v hv w hw hgen hnil hsol
      · exact h2 T A B inferInstance inferInstance hAE hBE u hu v hv w hw hgen hsol
  obtain ⟨n, hn⟩ := hinside
  refine ⟨m + n, ?_⟩
  rw [engelCommutator_add]
  have hmap := engelCommutator_map T.subtype w (u * v) n
  rw [hn, map_one] at hmap
  exact hmap.symm

end OMA.R_Kourovka_1_40_kourovka_1_40_R1_H2_R1
