# Review of the box connectivity proof

26 December 2026 · AI-assisted mathematical review by OpenAI Codex

I checked [EVERYBOX.md at 3ae0de9](https://github.com/SeanHiseman/Connectivity-of-domino-tilings-in-3D-boxes/blob/3ae0de9ce2cce6d08e8c5e1c0f85741e86b0b09c/notes/EVERYBOX.md), which addresses [Klivans and Saldanha, Question 4.3](https://arxiv.org/pdf/2507.22625#page=9). **Lemma 2 is false with the stated vertex definition of crossing. The following replacement proves both conclusions needed in Lemma 3. With that repair I find the connectivity argument sound.** This is a hand check without formal verification or human peer review.

## A counterexample to the crossing statement

Use a 3×4×2 box. Index sites by their lower left corners starting at (0,0), black for even coordinate sum. Both floors have this pattern, top row first. Arrows point to the partner in the same floor and X marks a vertical.

```text
> < X
v v X
^ ^ X
> < X
```

Put p = (2,2), q = (2,3). The following table traces **one** line from the black vertical at site (2,2) to the white vertical at site (2,3). The compass directions give the incident faces relative to each vertex. Pair the two indicated ends at each visit. Pair any remaining two ends there together. Elsewhere choose any non-crossing pairing.

| Vertex | Enters from | Leaves into |
|---|---|---|
| q | SE | SW |
| p | NW | SW |
| (2,1) | NW | SW |
| (1,1) | SE | SW |
| (0,1) | SE | NE |
| (0,2) | SE | NE |
| (0,3) | SE | NE |
| (1,3) | NW | NE |
| q | NW | NE |

Every indicated pair consists of adjacent faces with opposite signs. Take Γ to be the seven arcs **from p to the second visit to q**, closed by the straight grid edge qp. The first arc from q to p runs inside the face to the left of qp, strictly inside Γ except at its ends. Draw stack arcs slightly bowed into their faces as required in the note.

At the first visit to q the SE end is outside and the SW end is inside. This is a crossing. At p the outgoing end lies on Γ. At the second visit to q the incoming end lies on Γ. Neither visit counts as a crossing under the definition in §2. The spare pair at p is on the right, and at all intermediate vertices spare pairs stay on one side by non-crossing. Thus exactly one line crosses exactly once, although both endpoints are outside. The missing change of side occurs across a shared stretch of Γ. In Lemma 3(a) the loop in this example can be cut off. I checked the table against the flow rules and replayed the simplified line. One flip removes the two indicated verticals.

## Replacement for Lemma 2

Let Γ be a simple closed curve made of full face arcs and possibly one interior grid edge, avoiding the box corners. At each grid vertex on Γ, count all incident arc or half-arc ends that depart geometrically into the **strict interior** of Γ, ignoring arrow direction. Omit all ends belonging to Γ. **The total is even.**

Indeed, take all arcs and half arcs whose open interiors lie inside Γ. They form a finite graph with the charge centres as additional vertices. Each grid vertex strictly inside has even degree by conservation. Each enclosed charge has degree two or four, since Γ avoids the interior of its face. No box corner is inside. The remaining degrees are exactly the counts on Γ. Their sum is even by the handshaking lemma.

At any vertex where Γ follows a paired passage, the unused ends contribute zero or two by non-crossing. This also covers later contacts by the very same line.

* **Lemma 3(a).** At the first repeated vertex the loop uses out₁ and in₂. In cyclic order in₁, out₁, out₂, in₂ the remaining ends in₁ and out₂ are separated by the loop. Exactly one contributes, contradicting evenness. In the other order the proposed re-pairing is non-crossing and shortens the line.
* **Lemma 3(b,c).** Use the note's notation for the edge g between b and w. At p the incoming end is on the right of Γ. If the outgoing end is in b, there is no end between it and g on the left. Otherwise the incoming end is in w immediately to the right of g. In either case any spare pair stays together, by the empty sector in the first case and non-crossing in the second. At q the outgoing end is on the left by the reversed argument. The incoming end at p and outgoing end at q therefore contribute exactly one in total, since the interior lies on the same side all along the open edge g. All other contributions are even. This excludes the two different vertices of g. At a common vertex, simplicity forces the white arc immediately before the black one. Both have d = 2 there. Using a stack twice would require both vertices of g, so this also proves (b).

## Remaining checks

* **Executing the line.** For a same-colour step, the horizontal partners of the target cannot be arc sites on the line. Condition (c) would require an opposite-colour predecessor for a black target or successor for a white target, whereas this neighbour has the same colour. For a birth, (c) permits only the two birth sites to share a domino on the line. Each floor without their mutual domino needs one flip, so a birth costs at most three flips. These facts protect the original dominoes needed by later operations. Black runs advance forward, white runs backward, and meetings consume their terminal verticals. A direct corner half arc costs no moves.
* **Counting.** Each single hole supplies two ends and a double hole supplies four. A hole at a corner absorbs its own corner incidence exactly once. This gives both inequalities of Lemma 5. The two corner operations preserve all interface counts at completion, so global minimality still implies minimality in each new slab class. The difference argument also works for N = 2, where the only slab has no holes and its vertical count is even.
* **Move bound.** For a constructive proof, apply the counting inequalities whenever a chosen pairing has no vertical-to-vertical line. They need no minimality hypothesis. If no slab gives an immediate cancellation and some vertical remains, the difference argument forces adjacent excesses 2 and at least 0. Move to a black corner in the first slab. Recompute the second slab and either cancel or move to a white corner. Now the first slab has excess 2 and a corner hole, forcing a cancellation there. Thus at most three lines remove two verticals. Each simplified line takes O(ab) moves. For the planar finish, the usual domino heights agree on the boundary and differ by O(min(a,b)) per vertex. Flipping at a highest vertex among those where one height exceeds the other lowers that height by four, since any higher neighbour would also have positive difference. Repeating in both tilings gives O(ab min(a,b)) flips per floor. This fits the claimed O((ab)²N) total.

I reran `flow_check.js` on 2×2, 2×3, 2×4, 2×5 and 3×4 (5,821,883 slabs), `flow.py frozen`, 60 random 5×6×7 reductions and 354,731 single-line executions on 6×7 slabs. All passed. The exhaustive checker tests reachability and counting consequences. It does not test the definition of crossing in Lemma 2.
