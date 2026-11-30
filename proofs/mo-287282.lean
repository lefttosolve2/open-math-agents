import OMAStatements.S_mo_287282

namespace OMA.P_mo_287282

private lemma coarseRetract_of_orderOf_ne_zero {G : Type*} [Group G]
    {Γ : SimpleGraph G} {g : G} (hfin : orderOf g ≠ 0) :
    OMA.S_mo_287282.coarseRetract Γ g := by
  refine ⟨fun _ => ⟨1, one_mem _⟩, (Finset.range (orderOf g)).sup (fun k => Γ.dist 1 (g ^ k)), ?_, ?_⟩
  · intro n
    have hpos : 0 < orderOf g := Nat.pos_of_ne_zero hfin
    have hposZ : (0 : ℤ) < (orderOf g : ℤ) := by exact_mod_cast hpos
    have hnonneg : 0 ≤ n % (orderOf g : ℤ) := Int.emod_nonneg n (ne_of_gt hposZ)
    have hlt : n % (orderOf g : ℤ) < (orderOf g : ℤ) := Int.emod_lt_of_pos n hposZ
    set r : ℕ := (n % (orderOf g : ℤ)).toNat
    have hr_cast : (r : ℤ) = n % (orderOf g : ℤ) := Int.toNat_of_nonneg hnonneg
    have hr_lt : r < orderOf g := by omega
    have hpow : g ^ n = g ^ r := by
      rw [← zpow_mod_orderOf g n, ← hr_cast, zpow_natCast]
    change Γ.dist 1 (g ^ n) ≤ _
    rw [hpow]
    exact Finset.le_sup (f := fun k => Γ.dist 1 (g ^ k)) (Finset.mem_range.mpr hr_lt)
  · intro h k
    change Γ.dist 1 1 ≤ _
    simp

private lemma zpow_injective_of_orderOf_eq_zero {G : Type*} [Group G]
    {g : G} (hord : orderOf g = 0) :
    Function.Injective (fun m : ℤ => g ^ m) := by
  intro m n hmn
  dsimp only at hmn
  have h1 : g ^ (m - n) = 1 := by
    rw [zpow_sub, hmn, mul_inv_cancel]
  have h2 : g ^ (m - n).natAbs = 1 := by
    rcases Int.natAbs_eq (m - n) with hpos | hneg
    · rw [← zpow_natCast, ← hpos, h1]
    · have hneg' : ((m - n).natAbs : ℤ) = -(m - n) := by omega
      rw [← zpow_natCast, hneg', zpow_neg, h1, inv_one]
  have hdvd : orderOf g ∣ (m - n).natAbs := orderOf_dvd_of_pow_eq_one h2
  rw [hord, zero_dvd_iff] at hdvd
  omega

private lemma coarseRetract_of_undistorted {G : Type*} [Group G]
    {Γ : SimpleGraph G} (hconn : Γ.Connected) {g : G}
    (hu : OMA.S_mo_287282.undistorted Γ g) :
    OMA.S_mo_287282.coarseRetract Γ g := by
  by_cases hfin : orderOf g ≠ 0
  · exact coarseRetract_of_orderOf_ne_zero hfin
  · push Not at hfin
    rcases hu with hne | ⟨K, hK, hdist⟩
    · exact absurd hfin hne
    have hdist_tri : ∀ a b c : G, Γ.dist a c ≤ Γ.dist a b + Γ.dist b c := by
      intro a b c
      obtain ⟨p, hp⟩ := (hconn a b).exists_walk_length_eq_dist
      obtain ⟨q, hq⟩ := (hconn b c).exists_walk_length_eq_dist
      calc Γ.dist a c ≤ (p.append q).length := SimpleGraph.dist_le _
        _ = p.length + q.length := SimpleGraph.Walk.length_append p q
        _ = Γ.dist a b + Γ.dist b c := by rw [hp, hq]
    have hnatAbs_cast : ∀ z : ℤ, (z.natAbs : ℝ) = |(z : ℝ)| := by
      intro z
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hinj := zpow_injective_of_orderOf_eq_zero hfin
    have hlin : ∀ m n : ℤ,
        ((m - n).natAbs : ℝ) ≤ (2 * K : ℝ) * (Γ.dist (g ^ m) (g ^ n) : ℝ) := by
      intro m n
      by_cases hmn : m = n
      · subst hmn; simp
      · have hgn : g ^ m ≠ g ^ n := fun h => hmn (hinj h)
        have hdne : Γ.dist (g ^ m) (g ^ n) ≠ 0 := by
          intro hd0
          rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd0 with heq | hnr
          · exact hgn heq
          · exact hnr (hconn (g ^ m) (g ^ n))
        have hd1 : 1 ≤ Γ.dist (g ^ m) (g ^ n) := Nat.pos_of_ne_zero hdne
        have hnat : (m - n).natAbs ≤ 2 * K * Γ.dist (g ^ m) (g ^ n) := by
          have h1 := (hdist m n).1
          nlinarith
        have hreal : ((m - n).natAbs : ℝ) ≤ ((2 * K * Γ.dist (g ^ m) (g ^ n) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simpa [Nat.cast_mul, mul_assoc] using hreal
    let φ : G → ℝ := fun x => ⨅ m : ℤ, (m : ℝ) + (2 * K : ℝ) * (Γ.dist x (g ^ m) : ℝ)
    have hbdd : ∀ x : G, BddBelow (Set.range (fun m : ℤ =>
        (m : ℝ) + (2 * K : ℝ) * (Γ.dist x (g ^ m) : ℝ))) := by
      intro x
      refine ⟨-(2 * K : ℝ) * (Γ.dist 1 x : ℝ), ?_⟩
      rintro _ ⟨m, rfl⟩
      have htri : Γ.dist 1 (g ^ m) ≤ Γ.dist 1 x + Γ.dist x (g ^ m) :=
        hdist_tri 1 x (g ^ m)
      have htriR : (Γ.dist 1 (g ^ m) : ℝ) ≤ (Γ.dist 1 x : ℝ) + (Γ.dist x (g ^ m) : ℝ) := by
        exact_mod_cast htri
      have hlin0 := hlin m 0
      simp only [sub_zero, zpow_zero] at hlin0
      rw [SimpleGraph.dist_comm] at hlin0
      have habs : -(m : ℝ) ≤ (m.natAbs : ℝ) := by
        rw [hnatAbs_cast m]
        exact neg_le_abs (m : ℝ)
      have hK0 : (0 : ℝ) ≤ (2 * K : ℝ) := by positivity
      nlinarith
    have hlip_one : ∀ a b : G, φ a ≤ φ b + (2 * K : ℝ) * (Γ.dist a b : ℝ) := by
      intro a b
      have hle : φ a - (2 * K : ℝ) * (Γ.dist a b : ℝ) ≤ φ b := by
        apply le_ciInf
        intro m
        have h1 : φ a ≤ (m : ℝ) + (2 * K : ℝ) * (Γ.dist a (g ^ m) : ℝ) :=
          ciInf_le (hbdd a) m
        have htri : Γ.dist a (g ^ m) ≤ Γ.dist a b + Γ.dist b (g ^ m) :=
          hdist_tri a b (g ^ m)
        have htriR : (Γ.dist a (g ^ m) : ℝ) ≤ (Γ.dist a b : ℝ) + (Γ.dist b (g ^ m) : ℝ) := by
          exact_mod_cast htri
        have hK0 : (0 : ℝ) ≤ (2 * K : ℝ) := by positivity
        nlinarith
      linarith
    have hlip : ∀ a b : G, |φ a - φ b| ≤ (2 * K : ℝ) * (Γ.dist a b : ℝ) := by
      intro a b
      rw [abs_sub_le_iff]
      constructor
      · linarith [hlip_one a b]
      · have := hlip_one b a
        rw [SimpleGraph.dist_comm] at this
        linarith
    have hphi_zpow : ∀ n : ℤ, φ (g ^ n) = (n : ℝ) := by
      intro n
      apply le_antisymm
      · have h1 := ciInf_le (hbdd (g ^ n)) n
        simp only [SimpleGraph.dist_self, Nat.cast_zero, mul_zero, add_zero] at h1
        exact h1
      · apply le_ciInf
        intro m
        have h1 := hlin n m
        have habs : (n : ℝ) - (m : ℝ) ≤ ((n - m).natAbs : ℝ) := by
          rw [hnatAbs_cast (n - m), Int.cast_sub]
          exact le_abs_self ((n : ℝ) - (m : ℝ))
        linarith
    let f : G → Subgroup.zpowers g :=
      fun x => ⟨g ^ ⌊φ x⌋, Subgroup.mem_zpowers_iff.mpr ⟨⌊φ x⌋, rfl⟩⟩
    refine ⟨f, 2 * K * K + 2 * K, ?_, ?_⟩
    · intro n
      change Γ.dist (g ^ ⌊φ (g ^ n)⌋) (g ^ n) ≤ _
      rw [hphi_zpow n, Int.floor_intCast, SimpleGraph.dist_self]
      exact Nat.zero_le _
    · intro h k
      change Γ.dist (g ^ ⌊φ h⌋) (g ^ ⌊φ k⌋) ≤ _
      have hfl_h := Int.floor_le (φ h)
      have hlt_h := Int.lt_floor_add_one (φ h)
      have hfl_k := Int.floor_le (φ k)
      have hlt_k := Int.lt_floor_add_one (φ k)
      have hdiff := hlip h k
      rw [abs_sub_le_iff] at hdiff
      have hna_R : ((⌊φ h⌋ - ⌊φ k⌋).natAbs : ℝ) ≤ (2 * K : ℝ) * (Γ.dist h k : ℝ) + 1 := by
        rw [hnatAbs_cast (⌊φ h⌋ - ⌊φ k⌋), Int.cast_sub, abs_sub_le_iff]
        constructor <;> linarith
      have hna_N : (⌊φ h⌋ - ⌊φ k⌋).natAbs ≤ 2 * K * Γ.dist h k + 1 := by
        have hR : ((⌊φ h⌋ - ⌊φ k⌋).natAbs : ℝ) ≤ ((2 * K * Γ.dist h k + 1 : ℕ) : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_mul, mul_assoc] using hna_R
        exact_mod_cast hR
      have hupper := (hdist ⌊φ h⌋ ⌊φ k⌋).2
      nlinarith

end OMA.P_mo_287282

theorem OMA.solution : type_of% @OMA.S_mo_287282.main := by
  rintro ⟨n, rels, s, Γ, hconn, _, hnot⟩
  apply hnot
  intro g
  by_cases hu : OMA.S_mo_287282.undistorted Γ g
  · left
    exact OMA.P_mo_287282.coarseRetract_of_undistorted hconn hu
  · right
    exact hu
