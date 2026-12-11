# A more robust 113-face self-righting solid and a combined bound

**Wesley ter Haar (@mmwth), with OpenAI Codex · 11 December 2026.**

The exact program gives **10 ≤ F* ≤ 113** for the least number of faces of a nondegenerate homogeneous mono-monostatic polyhedron. Granaria and collaborators established the 113-face upper witness before this work. The lower endpoint follows from drdedge and stalkermustang's certificates for the separate monostable problem. Our contribution is a new equal-face-count geometry with greater tolerance to changes in mass distribution, an exact measurement of the improvement, and a joint replay of both endpoints for this problem. A second experiment describes why removing up to four faces directly from granaria's original shape fails.

## What changed in the geometry

Starting from [granaria’s 113-face body, PR #247861](https://github.com/lefttosolve2/open-math-agents/pull/247861), we moved the supporting planes to increase the smallest margin for an additional resting or balancing position. The search used derivatives of the true uniform-density centroid, followed by a projective and affine adjustment and rounding onto an integer grid. The submitted and reference solids each have 113 faces, 333 edges, 222 vertices and equilibrium counts (1 stable, 0 saddle, 1 unstable). The embedded rational vertices differ between the two shapes.

For each fixed exterior, consider a mass centre displaced from the exact centroid of the uniform solid. How far can it move in the worst direction before the body's unique resting and balancing positions or the required nondegeneracy first change? The radius of this ball is approximately **0.0000010548334731** in the source coordinates and **0.0000148530661272** in the new geometry's coordinates. The program rigorously compares the radii after scaling to the same volume. The new radius is **more than 14 times larger**. In the new body, just beyond the first boundary, a second unstable vertex and one saddle appear. This is a tolerance to mass-centre displacement at fixed shape. Printing changes the surface as well.

## Reproduce

Run `python3 -I run.py` under CPython 3.12 with NumPy installed. It runs offline. The final line contains the exact interval. The losslessly compressed JSON payloads contain explicit homogeneous integer quadruples. These quadruples give rational vertices (X/W, Y/W, Z/W); the face lists give their polygon cycles. The normal execution performs every check used in the claim.

- **Upper endpoint.** The code certifies the closed, connected oriented surface, strict convex faces and folds, and all pairwise support inequalities, including strict separation of every nonincident vertex. It accumulates signed tetrahedral volumes and moments as exact rational numbers. With that exact mass centroid it checks every face, vertex and edge for the equilibrium and nondegeneracy conditions. The searches that found the shape can be discarded.
- **Robustness.** For a fixed shape, each stable face or unstable vertex corresponds to an intersection of affine halfspaces in centre-position space. For an active feature, the distance to losing it is the least distance to a defining plane. For an inactive feature, the code finds the nearest point of its closed cell, using a supporting-plane lower bound or an exact projection certificate with up to three independent active constraints and nonnegative multipliers. The nearest cell boundary and every edge-endpoint projection plane cover the degeneracies in the contract. The distance to each fixed closed set is 1-Lipschitz, so a second, tightly enclosed evaluation point suffices for a rigorous interval about the true centroid. The code also checks that an explicit displacement beyond the limiting boundary changes the set of equilibria. All comparisons behind the claimed factor use rational intervals; the decimal values above summarize them.
- **Lower endpoint.** A mono-monostatic body has exactly one stable face and meets the related monostable problem's nondegeneracy assumptions. The verifier replays [drdedge's exact lower bound of ten](https://github.com/drdedge/open-math-agents/commit/f9402a227733f0f43d81e3e8338ff24342bb8a4f), building on [stalkermustang's earlier work](https://github.com/lefttosolve2/open-math-agents/pull/222294). Each nonstable face has a strictly longer blocking polar normal. Choosing blockers yields a rooted tree. If a smaller homogeneous counterexample existed, successive small generic vertex truncations would give a nine-face one while retaining the single stable face and strict face conditions. The proof covers all 286 unlabeled nine-label rooted trees. It replays exact Gram and lifted facet-moment infeasibility certificates. The solver's numerical proposals are untrusted. Every accepted dual witness passes exact integer inequalities. We include precomputed integer multipliers for cases sensitive to numerical warm starts, lossless encoding of the input stream, and checks that remain active when Python uses optimization flags. The geometric necessity of the moment inequalities is documented in the [pinned proof and appendices](https://github.com/drdedge/open-math-agents/blob/f9402a227733f0f43d81e3e8338ff24342bb8a4f/evidence/physics/fewest-faces-homogeneous-monostable-polyhedron/drdedge-1/README.md). The mathematical lower-bound argument belongs to its original authors.

## Supplementary experiment and prior work

In granaria's original exact 113-plane system, retaining all other supporting planes while removing any one creates at least one saddle. Removing any unordered pair creates at least two, any triple at least three, and any quadruple at least four. We recomputed the homogeneous mass centre and classified all 6,679,317 solids. Exactly 60 triples and 60 quadruples attain their respective minimum saddle counts. The [replay code, complete table and independent reduction of Schettini Gherardini's 56,946-face example to 5,453](https://github.com/mmwth/open-math-agents/tree/research/gomboc-ter-haar/research/gomboc-ter-haar) are available separately. These 6,679,317 cases concern those original equations only. They leave open other 112-face solids and the global minimum.

The first published explicit large constructions and their certification method are due to [Tancredi Schettini Gherardini](https://arxiv.org/abs/2609.07827). The small reference geometry is due to [granaria and collaborators, source commit f62c3ce](https://github.com/granaria/open-math-agents/commit/f62c3ce984d8a034082c23e4406a4a41790f7f8b). [rough93's PR #251988](https://github.com/lefttosolve2/open-math-agents/pull/251988) previously combined a lower endpoint of seven with that 113-face example.

## Upstream licence and attribution

The following licence and notice accompany the adapted Left to Solve certificate.

Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.

Licensing of this repository
----------------------------
- Source code of the site, the desk and the tools, and every Lean file in proofs/,
  reductions/ and statements/: Apache License 2.0 (see LICENSE). Each Lean proof
  remains credited to the GitHub account named in its header.
- Problem texts and metadata in data/ and content/ that are taken from the OEIS,
  MathOverflow or Mathematics Stack Exchange: Creative Commons Attribution-ShareAlike
  4.0 International (CC BY-SA 4.0), the licence of those sources. Each problem keeps a
  link to its source page.
- Formal statements imported from google-deepmind/formal-conjectures: Apache License 2.0,
  Copyright The Formal Conjectures Authors.
- Problem descriptions from erdosproblems.com, the Open Problem Garden, arXiv papers and
  other sources remain the property of their authors; this repository quotes them with a
  link to the source.
- Sponsor names and logos in public/sponsor-logos/ are trademarks of their owners and are
  not covered by these licences.

Earlier contributions
---------------------
Proofs and other files merged before 29 November 2026 were submitted without an explicit licence line. They are
published here under the same terms as above; any author who disagrees can ask for their file to be removed by
opening an issue.



                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

