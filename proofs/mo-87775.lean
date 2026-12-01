import OMAStatements.S_mo_87775

open Finset Module LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_87775.main := by
  intro k _ V _ _ _ r n hn hV m hm hs
  classical
  let d (i : Fin n) := r + 1 - m i
  have hd : (∑ i, d i) = r := by
    dsimp [d]
    rw [sum_tsub_distrib _ (fun i _ => hm i), sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hs]
    have he : n * r = (n-1) * r + r := by
      calc
        n * r = ((n - 1) + 1) * r := by rw [show n - 1 + 1 = n by omega]
        _ = _ := by rw [Nat.add_mul, Nat.one_mul]
    change n * (r+1) - ((n-1)*r+n) = r
    rw [Nat.mul_add, Nat.mul_one, he]
    omega
  constructor
  · let W := (i : Fin n) → Fin (d i) → k
    have hW : finrank k W = r := by simpa [W, Module.finrank_pi_fintype] using hd
    let e : V ≃ₗ[k] k × W := LinearEquiv.ofFinrankEq V (k × W) (by simp [finrank_prod, hW, hV, add_comm])
    let L : V →ₗ[k] W := (LinearMap.snd k k W).comp e.toLinearMap
    let Ls (i : Fin n) : V →ₗ[k] (Fin (d i) → k) := (LinearMap.proj i).comp L
    have hL : Function.Surjective L := by
      intro y
      refine ⟨e.symm (0,y), ?_⟩
      simp [L]
    have hLs (i : Fin n) : Function.Surjective (Ls i) := by
      intro y
      obtain ⟨x, hx⟩ := hL (Pi.single i y)
      exact ⟨x, by simp [Ls, hx]⟩
    refine ⟨fun i => ker (Ls i), ?_, ?_⟩
    · intro i
      have hr := (Ls i).finrank_range_add_finrank_ker
      rw [range_eq_top.mpr (hLs i), finrank_top, hV] at hr
      have hz : finrank k (Fin (d i) → k) = d i := by simp
      rw [hz] at hr
      change finrank k ↥(ker (Ls i)) = m i
      have hmi := hm i
      dsimp [d] at hr
      omega
    · have hker : (⨅ i, ker (Ls i)) = ker L := by
        rw [← ker_pi]
        rfl
      have hr := L.finrank_range_add_finrank_ker
      rw [range_eq_top.mpr hL, finrank_top, hW, hV] at hr
      rw [hker]
      omega
  · rintro p ⟨U, hU, hdim⟩
    let Q := (i : Fin n) → V ⧸ U i
    let L : V →ₗ[k] Q := LinearMap.pi fun i => (U i).mkQ
    have hq (i : Fin n) : finrank k (V ⧸ U i) = d i := by
      have hr := (U i).finrank_quotient_add_finrank
      rw [hV, hU] at hr
      dsimp [d]
      omega
    have hQ : finrank k Q = r := by
      change finrank k ((i : Fin n) → V ⧸ U i) = r
      rw [Module.finrank_pi_fintype]
      simpa only [hq] using hd
    have hrange : finrank k (range L) ≤ r := (Submodule.finrank_le _).trans_eq hQ
    have hr := L.finrank_range_add_finrank_ker
    have hker : ker L = ⨅ i, U i := by
      change LinearMap.ker (LinearMap.pi (fun i => (U i).mkQ)) = _
      rw [LinearMap.ker_pi]
      exact congrArg iInf (funext fun i => (U i).ker_mkQ)
    rw [hV, hker] at hr
    change (1 : ℤ) ≤ p
    omega
