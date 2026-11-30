# The retained endpoint at K=58

Write x for the number of two-pair four-sets, y for the number of monochromatic four-sets, δ for the ordered chord deficit, and F for the unused dense-radius packing capacity. From equations (5) and (6) of `GP_SHADOW_K58.md`, with λ=44/3 and R=864K−46620, retain the packing slack to get

    23310 ≤ 3g+7x+λH−(λ/14)M₃,
    H ≤ R/2−F/2−3x/2−19δ/2−113y+M₃/14.

Substitute g=1332+4x+2δ+20y. The mixed five-set terms cancel. At K=58, R=3492 and 3996+(22/3)R−23310=6294. Hence

    9x + 400δ + 4792y + 22F ≤ 18882.                         (1)

All terms are nonnegative integers. The chord collision identity makes δ even. Equation (1) therefore gives δ≤46, y≤3, and F≤858. The independent mixed-conic inequality (5) of `../geometry/MIXED_FIVE_FLAG_BUDGET.md` gives the stronger individual bound x≤83, since 42x≤R=3492. These are simultaneous necessary conditions.

The ordinary packing lemma `../../round2/h1/PACKING_RESIDUAL.md`, section 7, gives F≥53q for the total q of partial dense apex–radius pairs (multiplicity from 13 to 35). Thus q≤16 and at least 42 of the 58 dense pairs have the full multiplicity 36. If k_a is the number of saturated radii at apex a, then Σ_a max(k_a−1,0)≥42−37=5. This sum allows several excess radii at one apex. In particular at least one apex supports two distinct saturated radii.

Every unsaturated chord costs at least two units of δ, so at most 23 of the 666 chords are unsaturated and at least 643 have seventeen doubleton radius classes and one singleton. On the registered H1 core the hull constraint 38h≤222+δ gives h≤7. The inequalities above do not yet rule out K=58.
