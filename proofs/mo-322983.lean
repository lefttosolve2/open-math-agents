import OMAStatements.S_mo_322983

open Filter Hindman OMA.S_mo_322983

private theorem divMem (U : Ultrafilter ℕ+) (hU : @Add.add (Ultrafilter ℕ+) Ultrafilter.add U U = U) (k : ℕ) (hk : 0 < k) :
    {x : ℕ+ | k ∣ (x : ℕ)} ∈ U := by
  have hr : ∀ᶠ (x : ℕ+) in U, ∃ r : Fin k, (x : ℕ) % k = r.val :=
    Eventually.of_forall fun x => ⟨⟨_, Nat.mod_lt _ hk⟩, rfl⟩
  obtain ⟨r, hr⟩ := Ultrafilter.eventually_exists_iff.mp hr
  have hs : ∀ᶠ (x : ℕ+) in U, ∀ᶠ (y : ℕ+) in U, ((x + y : ℕ+) : ℕ) % k = r.val := by
    rw [← Ultrafilter.eventually_add U U (fun z : ℕ+ => (z : ℕ) % k = r.val)]
    rw [← hU] at hr
    exact hr
  change ∀ᶠ (x : ℕ+) in U, k ∣ (x : ℕ)
  refine hs.mono fun x hx => ?_
  obtain ⟨y, hxy, hy⟩ := (hx.and hr).exists
  rw [PNat.add_coe] at hxy
  have aux : (x : ℕ) + k * ((y : ℕ) / k) = k * (((x : ℕ) + (y : ℕ)) / k) := by
    have h₁ := Nat.mod_add_div ((x : ℕ) + (y : ℕ)) k
    have h₂ := Nat.mod_add_div (y : ℕ) k
    omega
  exact (Nat.dvd_add_iff_left (dvd_mul_right k ((y : ℕ) / k))).mpr
    (by rw [aux]; exact dvd_mul_right _ _)

private theorem tailMem (U : Ultrafilter ℕ+) (hU : @Add.add (Ultrafilter ℕ+) Ultrafilter.add U U = U) (s : Stream' ℕ+)
    (hs : FS s ∈ U) (hd : ∀ x ∈ FS s.tail, (s.head : ℕ) + 1 ∣ (x : ℕ)) :
    FS s.tail ∈ U := by
  have hnot : ¬ (s.head : ℕ) + 1 ∣ (s.head : ℕ) :=
    fun h => Nat.not_succ_le_self _ (Nat.le_of_dvd s.head.2 h)
  refine mem_of_superset (inter_mem hs (divMem U hU ((s.head : ℕ) + 1) (Nat.succ_pos _))) ?_
  rintro x ⟨hx, hxdiv⟩
  change (s.head : ℕ) + 1 ∣ (x : ℕ) at hxdiv
  cases hx with
  | head' => exact False.elim (hnot hxdiv)
  | tail' => assumption
  | cons' =>
    rw [PNat.add_coe] at hxdiv
    exact False.elim (hnot ((Nat.dvd_add_iff_left (hd _ (by assumption))).mpr hxdiv))

-- Adapted from Mathlib's Hindman.exists_FS_of_large, carrying an index
-- and requiring the next large set to satisfy two further constraints.
private theorem diagonal (U : Ultrafilter ℕ+) (hU : @Add.add (Ultrafilter ℕ+) Ultrafilter.add U U = U)
    (B : ℕ → Set ℕ+) (hB : ∀ n, B n ∈ U) :
    ∃ s : Stream' ℕ+, ∀ n : ℕ, FS (s.drop n) ⊆ B n ∧
      ∀ x ∈ FS (s.drop n).tail, ((s.drop n).head : ℕ) + 1 ∣ (x : ℕ) := by
  let State := ℕ × {S : Set ℕ+ // S ∈ U}
  have pick (p : State) :
      (p.2.val ∩ {x | ∀ᶠ y in U, x + y ∈ p.2.val}).Nonempty := by
    have hs := p.2.property
    have hs' : p.2.val ∈ @Add.add (Ultrafilter ℕ+) Ultrafilter.add U U := by rw [hU]; exact hs
    exact Ultrafilter.nonempty_of_mem (inter_mem hs hs')
  let f (p : State) := (pick p).some
  let next (p : State) : State :=
    (p.1 + 1, ⟨((p.2.val ∩ {y | f p + y ∈ p.2.val}) ∩ B (p.1+1)) ∩
      {y : ℕ+ | (f p : ℕ)+1 ∣ (y : ℕ)},
      inter_mem (inter_mem (inter_mem p.2.property (pick p).some_mem.2) (hB _))
        (divMem U hU _ (Nat.succ_pos _))⟩)
  have good : ∀ a : Stream' ℕ+, ∀ x ∈ FS a, ∀ p : State,
      a = Stream'.corec f next p → x ∈ p.2.val := by
    intro a x hx
    induction hx with
    | head' b =>
      rintro p rfl
      rw [Stream'.corec_eq, Stream'.head_cons]
      exact (pick p).some_mem.1
    | tail' b x hx ih =>
      rintro p rfl
      have ht := ih (next p) (by rw [Stream'.corec_eq, Stream'.tail_cons])
      exact ht.1.1.1
    | cons' b x hx ih =>
      rintro p rfl
      have ht := ih (next p) (by rw [Stream'.corec_eq, Stream'.tail_cons])
      rw [Stream'.corec_eq, Stream'.head_cons]
      exact ht.1.1.2
  let start : State := (0, ⟨B 0, hB 0⟩)
  let s := Stream'.corec f next start
  have state (n : ℕ) : ∃ p : State, p.1 = n ∧ p.2.val ⊆ B n ∧
      s.drop n = Stream'.corec f next p := by
    induction n with
    | zero => exact ⟨start, rfl, fun _ hx => hx, rfl⟩
    | succ n ih =>
      obtain ⟨p, rfl, _, hp⟩ := ih
      refine ⟨next p, rfl, fun _ hx => hx.1.2, ?_⟩
      rw [← Stream'.tail_drop', hp, Stream'.corec_eq, Stream'.tail_cons]
  refine ⟨s, fun n => ?_⟩
  obtain ⟨p, _, hp, he⟩ := state n
  refine ⟨fun x hx => hp (good _ x hx p he), ?_⟩
  rw [he, Stream'.corec_eq, Stream'.tail_cons, Stream'.head_cons]
  exact fun x hx => (good _ x hx (next p) rfl).2

theorem OMA.solution : type_of% @OMA.S_mo_322983.main := by
  intro A
  constructor
  · intro h s
    obtain ⟨U, hU, hs⟩ := exists_idempotent_ultrafilter_le_FS s
    obtain ⟨a, b, hab⟩ := h U hU
    obtain ⟨t, ht⟩ := exists_FS_of_large U hU (FS s ∩ affinePreimage A a b)
      (inter_mem hs hab)
    exact ⟨t, a, b, ht⟩
  · intro h U hU
    by_contra hn
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ+ × ℤ)
    let B : ℕ → Set ℕ+ := fun n => (affinePreimage A (f n).1 (f n).2)ᶜ
    have hB : ∀ n, B n ∈ U := fun n =>
      Ultrafilter.compl_mem_iff_notMem.mpr (fun hmem => hn ⟨(f n).1, (f n).2, hmem⟩)
    obtain ⟨s, hs⟩ := diagonal U hU B hB
    obtain ⟨t, a, b, ht⟩ := h s
    obtain ⟨V, hV, htV⟩ := exists_idempotent_ultrafilter_le_FS t
    have hsV : ∀ n : ℕ, FS (s.drop n) ∈ V := by
      intro n
      induction n with
      | zero => exact mem_of_superset htV (fun _ hx => (ht hx).1)
      | succ n ih =>
        rw [← Stream'.tail_drop']
        exact tailMem V hV (s.drop n) ih (hs n).2
    obtain ⟨n, hpair⟩ := hf (a, b)
    have hneg : B n ∈ V := mem_of_superset (hsV n) (hs n).1
    dsimp only [B] at hneg
    rw [hpair] at hneg
    have hpos : affinePreimage A a b ∈ V := mem_of_superset htV (fun _ hx => (ht hx).2)
    exact (Ultrafilter.compl_mem_iff_notMem.mp hneg) hpos
