import OMAReductions.R_oeis_a399998_R1

/-!
Dyadic first-passage growth from two observable block estimates.
For the record at level j+1, x(j) is the height one time step before arrival.
H1 concerns the total of these heights and H2 the change under x ↦ a(x)^2.
The seed certificate is reused from the shika198610 A399998 research log
(commit df0bc72). The growth argument uses the merged parent's record gap.
-/
namespace OMA.R_oeis_a399998_R1_H1_R1
open OMA.R_oeis_a399998_R1.NestedSquare

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem twoRecords {a T : ℕ → ℕ} (az : a 0 = 0)
    (step : ∀ n, a (n+1) = a (n-a (a n)^2)+1)
    (hit : ∀ v, a (T v) = v) : 509 ≤ T 33 ∧ 1025 ≤ T 43 := by
  let packed : ℕ := 0x2427262624282a262a28282828282627272a27252726272627282a2625262327292729272727272725272624262a262526282627292524272625252629242627252326262623262926242527262922252626292624222523252624222525252222282228262626262324252628252224202524252928252325262125212725252520272524252822242525242422282425262421232324272225212325222524212427232324272124222428212124242320202724222526222322232720272120241f24232022272122251e202321262424202326222323262223242624222024232326211f231e202321232122232126221f1f25232222251f221e22261f222025231e1f221f21222022211d222420231e23221f25211e1f251f21202423211f222521212024201d1f211e20201f221e2521242020222121201e201d20241e211f241d201e212120211f241f1c22231d201f22211f1d201d1f1d1e201e1f1d1f1e1f2421201e231b251e1c1d1f201e231e1e21231f1f211e20241d1f1c211f21221d1d1c241d1e201f1e1e1c1e1b1d1e1c211e1c251e1c1d221e1d1d1b1f211c1d1b201d20241d1b1b211d231f1e1e201b1c211c1d1c231b1d1a201b1d1e1d1a201a1b201c1c1e1d1b1f1d1d1c1c1a1b221b1c1e1f1b1b231c1a1f201c1b1b1d1d1f1a1b1c1b191b221a211b1f1a1e1d1a1c1b191a1b1b1a1d1c191e1c1a191a1919211a1c1c1e1a1a1c1a181d181b1a1a1c181a191b1b1a18191a1e201e1b171d19191b1918191a1a191e19171f18191a1c1b181d181b1e1918181819171b1718191817181c181a1a1817181719181d16161e171817181a171c17181d1817171719151b1617181716161b1717191516171618181a1618151615161519171816171c151817161817171516151617181717161b17141a1517171615151a171817141616151417191417141514141613171713161514141615121613141514151518131615141314151414161513141314181713151213141314131715141413121314131214141213121311161212111213121312131413131211121315111310111211121111111212111011121112131210111011101310110f111210111011121411100f111110111010101011100f1011100f0f0f0f100f0e11100f0f0e130e0f0e0f100e13100f0e100d0f0e0e0e120f0e0d0f0f0e100d0e0d0d0d0e0d0d0d0f0e0d0c0c0e0d0c0c110e0d0c0e100d0c0e0d0c0d0b0d0d0f0c100d0c0b0c0a0c0b0d0b0f0c0b0e0c0c0b0a0c0b0d0b0a0c0e0b0a0c0b0a0c090d0a0d0a0e0b0a0d0b080a090c0a0d0a090c0a0c090a0a090c09070a0a0b0a0c09070b070b08090a060b080609060a070808050a06050708090607070508050906070804080604070407050606030704050504060305040305030403030402030202010100
  let tab (n : ℕ) := (packed >>> (8*n)) % 256
  have cert : tab 0 = 0 ∧ ((List.range 1025).all (fun n =>
      decide ((n < 1024 → tab (n+1) = tab (n-tab (tab n)^2)+1) ∧
         (n < 509 → tab n < 33) ∧ tab n < 43))) = true := by decide +kernel
  have point (n : ℕ) (hn : n ≤ 1024) :=
    of_decide_eq_true (List.all_eq_true.mp cert.2 n (List.mem_range.mpr (show n < 1025 by omega)))
  have agree := prefix_agrees 1024 az cert.1 (fun i _ => step i)
    (fun i hi => (point i hi.le).1 hi)
  constructor
  · by_contra! bad
    have h := (point (T 33) (by omega)).2.1 bad
    rw [← agree (T 33) (by omega), hit] at h
    omega
  · by_contra! bad
    have h := (point (T 43) (by omega)).2.2
    rw [← agree (T 43) (by omega), hit] at h
    omega

/-- Occupation of large heights immediately before records. -/
def H1 : Prop := ∀ a T : ℕ → ℕ, (a 0 = 0 ∧ (∀ n, a (n+1) = a (n-a (a n)^2)+1) ∧ (∀ v, a (T v)=v) ∧ (∀ v n, v ≤ a n → T v ≤ n)) → ∀ k ≥ 43,
  2*T k ≤ (∑ i ∈ Finset.range k, a (T (k+i+1)-1))

/-- On these same samples, squaring the nested value preserves total mass. -/
def H2 : Prop := ∀ a T : ℕ → ℕ, (a 0 = 0 ∧ (∀ n, a (n+1) = a (n-a (a n)^2)+1) ∧ (∀ v, a (T v)=v) ∧ (∀ v n, v ≤ a n → T v ≤ n)) → ∀ k ≥ 43,
  (∑ i ∈ Finset.range k, a (T (k+i+1)-1)) ≤ (∑ i ∈ Finset.range k, a (a (T (k+i+1)-1))^2)

theorem dyadic {a T : ℕ → ℕ} (r : (a 0 = 0 ∧ (∀ n, a (n+1) = a (n-a (a n)^2)+1) ∧ (∀ v, a (T v)=v) ∧ (∀ v n, v ≤ a n → T v ≤ n))) (mass : H1) (energy : H2)
    {k : ℕ} (hk : 43 ≤ k) : 3*T k ≤ T (2*k) := by
  obtain ⟨az, step, hit, first⟩ := r
  let e (j : ℕ) := (a (a (T (j+1)-1)))^2
  have total (d : ℕ) :
      T k + (∑ i ∈ Finset.range d, e (k+i)) ≤ T (k+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ]
      have g := (first_passage_gap az step hit first (v := k+d) (by omega)).1
      change T (k+d)+1+e (k+d) ≤ T (k+d+1) at g
      simpa only [Nat.add_succ] using
        (show T k + ((∑ i ∈ Finset.range d, e (k+i)) + e (k+d)) ≤ T (k+d+1) by omega)
  have z := (mass a T ⟨az,step,hit,first⟩ k hk).trans (energy a T ⟨az,step,hit,first⟩ k hk)
  change 2*T k ≤ ∑ i ∈ Finset.range k, e (k+i) at z
  have g := total k
  rw [show k+k=2*k by omega] at g
  omega

theorem growth {a T : ℕ → ℕ} (r : (a 0 = 0 ∧ (∀ n, a (n+1) = a (n-a (a n)^2)+1) ∧ (∀ v, a (T v)=v) ∧ (∀ v n, v ≤ a n → T v ≤ n))) (dbl : ∀ k ≥ 43, 3*T k ≤ T (2*k)) :
    ∀ v ≥ 33, v^3 ≤ T v^2 := by
  obtain ⟨az, step, hit, first⟩ := r
  obtain ⟨r33, r43⟩ := twoRecords az step hit
  have mono : Monotone T := fun _ _ h => first _ _ (by rw [hit]; exact h)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    by_cases small : v ≤ 85
    · by_cases low : v < 43
      · exact (Nat.pow_le_pow_left (by omega : v ≤ 42) 3).trans
          ((by decide : 42^3 ≤ 509^2).trans (Nat.pow_le_pow_left (r33.trans (mono hv)) 2))
      · exact (Nat.pow_le_pow_left small 3).trans
          ((by decide : 85^3 ≤ 1025^2).trans (Nat.pow_le_pow_left (r43.trans (mono (by omega))) 2))
    · let k := v/2
      have hk : 43 ≤ k := by dsimp [k]; omega
      have bounds : 2*k ≤ v ∧ v ≤ 2*k+1 := by dsimp [k]; omega
      have hyp := ih k (by dsimp [k]; omega) (by omega)
      have odd : (2*k+1)^3 ≤ 9*k^3 := by
        obtain ⟨b, he⟩ := Nat.exists_eq_add_of_le hk
        rw [he]
        ring_nf
        omega
      calc
        v^3 ≤ (2*k+1)^3 := Nat.pow_le_pow_left bounds.2 3
        _ ≤ 9*k^3 := odd
        _ ≤ 9*(T k)^2 := Nat.mul_le_mul_left _ hyp
        _ = (3*T k)^2 := by ring
        _ ≤ (T v)^2 := Nat.pow_le_pow_left ((dbl k hk).trans (mono bounds.1)) 2

theorem main : H1 → H2 → OMA.R_oeis_a399998_R1.H1 := by
  intro mass energy a T az step hit first v hv
  have r : (a 0 = 0 ∧ (∀ n, a (n+1) = a (n-a (a n)^2)+1) ∧ (∀ v, a (T v)=v) ∧ (∀ v n, v ≤ a n → T v ≤ n)) := ⟨az,step,hit,first⟩
  have grow := growth r (fun _ hk => dyadic r mass energy hk)
  have tv : v ≤ T v := by
    have h := half_bound az step (T v)
    rw [hit] at h
    omega
  have inner := grow v hv
  have outer := grow (T v) (by omega)
  have fourth : (v^2)^2 ≤ T (T v)^2 := calc
    (v^2)^2 = v^3*v := by ring
    _ ≤ (T v)^2 * T v := Nat.mul_le_mul inner tv
    _ = (T v)^3 := by ring
    _ ≤ _ := outer
  by_contra! bad
  have clash := Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)
  omega

end OMA.R_oeis_a399998_R1_H1_R1