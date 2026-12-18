# Reducing lower matchings to rows

2026-12-18. This note strengthens the matching test from [TWOSTRIPS.md](TWOSTRIPS.md) and gives a different exterior move. It proves the projected connectivity condition of [PATHS.md](PATHS.md#allowing-a-single-exterior-domino) for the entire two-strip family through t = 80, including the row variations below. It leaves an explicit finite graph problem for unbounded t. The proof for the finite range uses computer certificates. No outside review.

## Parameters and result

Use far-corner coordinates and uncut layers through t. Write

    a ≥ 2, b ≥ 1, w = a+b, n = t−w, h = n+1 ≥ 5,
    q = floor((t+1)²/4) − wn − 2t + 3,  0 ≤ q ≤ n−3,
    m = n−2−q.

The region R contains all levels below t and the following cells at level t.

* Keep the same X as in STRIPS. In rows 2 ≤ k ≤ h take i < a or j < b.
* In row k = 0 omit any one index i. In row k = 1 omit any three indices d₁ < d₂ < d₃. Call the retained cells of these two rows E.
* In row k = 2 take any q further cells Q in the gap a ≤ i ≤ t−2−b.

The earlier family has d₁ = p, d₂ = p+1, d₃ = t−1 and Q packed at the right. The new result allows the previous helper (a,t−a−2,2) to be in Q.

**Theorem for t ≤ 80.** R tiles exactly when all three conditions hold.

1. w ≤ n.
2. m ≥ 3.
3. The integers d₁ through d₃−1 include an index of an X cell in row 2.

For every tiling W of the complement, G(t,C,W) is connected. One can use just the exterior cell r = (a,b,n) at this level. This conclusion is about the graph of recorded partners. Consecutive links may have different lower completions.

**For arbitrary t**, the three conditions are necessary. The proof of sufficiency and projected connectivity works whenever the row graph defined below passes the matching and reachability test. The test depends only on t and w.

## What remains after the top matching

Let Y be the same strips as X at level t−1. Let Oᵢ = (i,t−2−i,1). The one-exit count of STRIPS applies verbatim. X has wn cells and fills all wn−1 places of Y, with one exit to an O. The row at k = 0 in E must fill the entire row immediately below it at level t−1. Row 1 in E occupies all but two O places. One goes to the exit and the other to the two k = 0 rows at levels t−2 and t−3, which are then forced.

We use the following elementary path observation. With upper indices 0 through N and lower indices 0 through N−1, upper index i can take i−1 or i when present. If the missing upper indices are d₁ < ... < dₗ, there is one unused lower index in each interval [dⱼ,dⱼ₊₁−1]. Every such choice works and uniquely determines the partners. Indeed each interval is an alternating path with one more lower than upper vertex, and the two end paths have forced matchings. Moving an unused index by one shifts one partner.

Consequently row 1 of E leaves one place in each of [d₁,d₂−1] and [d₂,d₃−1]. This gives condition 3. Q can only use the n−2 places at k = 2, i ≥ a and j ≥ b in level t−1. After translating indices this is the same path problem on n−1 upper indices. There are m unused places, with one in each interval.

For any such assignment on Q the remaining region B consists of

* the levels through t−2 with the two specified k = 0 rows omitted,
* the white corner at level t−1 with k ≥ h+1,
* the central part H at level t−1. This has the m unused places at k = 2 and all places with i ≥ a, j ≥ b at 3 ≤ k ≤ n−1.

Black means parity t and white the other parity. We shall prove more for B. In H one may choose **any** m places at k = 2 and n−k places at each 3 ≤ k ≤ n−1, subject only to i,j ≥ 1. In the verified range B tiles under conditions 1 and 2. One may delete any one white in H and any one black outside the forced corner and still tile B.

## Two obstructions for every size

**Forced corner.** Set c = t−2w+4. Take all cells of B with k−i−j ≥ c. The black ones have k−i−j ≥ c and the white ones ≥ c+1 by parity. Every neighbor of a white in this corner is in the corner. Every black there has its neighbor in direction +e₃ there too. In particular at level t−2 the black threshold is k ≥ h, so that the required k ≥ h+1 places at level t−1 are present. A corner white with k > 0 always has its −e₃ neighbor there.

If w > n then (w−n)² ≥ 6t−13 by q ≥ 0, so c ≤ −2. There is an extra corner white at k = 0, at level 0 for odd t and level 1 for even t. This violates Hall's inequality. If w ≤ n there is no such white. The corner is balanced and tiled by subtracting e₃ from each white. In fact these pairs are forced. All available blacks in the corner must be used and subtracting e₃ gives the largest possible drop in k on every pair. The total drop is fixed. Remove the corner from now on.

**Bottom two rows.** The black cells at (level,k) = (t−2,1) and (t−4,0) number (t−2)+(t−3). Their white neighbors can only be in (t−3,1), (t−5,0) and the m places at k = 2 in H. These give (t−3)+(t−4)+m places. Hence m ≥ 2. In fact 2 cannot occur. Put d = floor(t/2)−w. For t = 2z we have m = 4z+d−d²−5, odd. For t = 2z+1 we have m = 4z−3−d², congruent to 0 or 1 modulo 4.

## A single graph for all the positions of H

A row is specified by its level l and its k coordinate. Its cells are ordered by i. The graph has one numbered vertex for each place in each row of B after removing the corner. The numbers represent counts. They do not refer to particular cell coordinates.

For each internal white row (l,k) of length L and each number j from 1 through L, connect that white vertex to the following black vertices whenever the indicated row exists.

| Black row | Number |
|---|---:|
| (l+1,k) | j+1 |
| (l−1,k−1) | j |
| (l+1,k+1) | j |
| (l−1,k) | min(j,L−1) |

A white row of H has only the two lower-level rows available. Use j in (l−1,k−1) and **j+1** in (l−1,k). These are valid indices because H avoids both ends. The graph is balanced since removing the matched upper dominoes, the two rows with one O, and the corner from the color-balanced R preserves balance. Equivalently one can sum the row lengths, which depend only on t,w.

**Transfer lemma.** A perfect matching in this graph implies a tiling of B for every allowed placement of H. If it still has a perfect matching after deleting the last white number of a given H row and the first black number of a given black row, then any actual pair in those rows may be deleted.

*Proof.* Take an arbitrary set A of white cells in the physical region. In each white row select the first |A in that row| numbered vertices. In each black row the largest number reached is at most the number of actual neighbors of A in that row.

Indeed a nonempty set of j indices has at least j+1 neighbors when the row grows by one, from the union of the indices and their translates by one. In a shrinking row there are at least j neighbors unless the entire row was selected, in which case there are j−1. To see this, divide the indices into consecutive runs. Each run gains one place before deleting the two possible end positions, and a partial set meeting both ends has at least two runs. For H neither end is selected, giving at least j+1. Moving in the k direction preserves distinct indices. Taking the maximum of the incoming bounds suffices, regardless of overlap.

Thus the graph matching gives Hall's inequality for A. With a physical white deleted, the last number in its row is never needed. With a physical black deleted, a positive bound b in its row drops by at most one, and the graph also has at most b−1 available numbers up to b since number 1 has been removed. A zero bound needs no adjustment. This proves the deletion assertion. ∎

**One search in each direction.** Given a perfect matching, draw an arc from each matched black to every black neighbor of its white partner. Let z be the black matched to the last number of the k = 2 row of H. Check that z can reach every black matched to the last number of an H row, and that every first black number can reach z. Concatenation gives a directed path from the black to be deleted to the partner of the white to be deleted. Reassign the white partners along a simple such path to their successors. The rest of the matching is unchanged. This proves all the required pair deletions at once.

This is a sufficient test. Failure of the graph test alone would not prove a physical obstruction.

## Connecting the records using the apex

Assume the lower matching and deletion conclusions above. The cell r = (a,b,n) is outside X, E and Q. Its three lower neighbors lie in R. Thus W uses r–y with y = r+eᵢ. Write s = r−e₃. It belongs to H since n−1 ≥ 3.

**Normalize Q.** The path observation connects all assignments of Q by sliding one free place g at a time. Each slide is a flip on the changing cell x of Q with fourth cell f = x−e₁−e₂. Complete the flip by tiling B − {g,f}. The exit and the unused O are unchanged. We may therefore fix a common Q assignment.

**Prepare the strips.** For each exit in row 2 use the matching with constant outgoing index a−1 on the left or b−1 on the right in all rows above 2. Here the index on a side is its small coordinate, i on the left and j on the right. The sequence argument in [TWOSTRIPS.md](TWOSTRIPS.md#the-ordinary-components) connects all matchings with that exit to this one by trits. Keep E fixed for now. In each row the two cells of X closest to the central gap will be called the inner cells. They have i = a−1 and j = b−1 respectively.

**Remove one strip cell temporarily.** For y = r+e₁ take u = y−e₂, the right inner cell of row n. For y = r+e₂ take u = y−e₁, the left one. For y = r+e₃ take the inner cell of row h on the exiting side. In the prepared matching write v for the partner of u.

* If v is a common neighbor of u and r, flip to y–u and r–v. Then flip r from v to s.
* Otherwise u is on the exiting side in row n, with v = u−e₃. Put f = v−eᵢ where y = r+eᵢ. A trit replaces r–y, u–v, s–f by u–y, r–s, v–f. These cells form a cube minus opposite corners.

In the first case the first flip leaves the original lower completion available. For the second flip use B − {s,f}, where f = v−e₃. The trit in the second case also uses B − {s,f}. In either case v is now vacant in the strip matching.

**Reach the same matching with no exit.** With y–u and r–s, match X − {u} to Y by subtracting e₂ on the left and e₁ on the right. If u is in row n, change the inner cell directly above u in row h to subtract e₃ instead. Call this target Z. It fills Y once, as is seen row by row.

Move the cell whose target in Z is the vacancy to that place, and repeat until the old exit takes its target. To check that this gives all of Z, compare the prepared matching with Z. If u lies on the exiting side, only the inner column below u and the segment of row 2 from that column to the exit remain to change. The vacancy follows that column downwards and then the segment. If u lies on the opposite side, the first change is at the cell directly above u. Its previous place is (a−1,b−1,h), the target of the other inner cell of row h. The path then descends on the exiting side as before. There are no other differences.

Every change is a flip. During such a change there is one unused O off its support for the two bottom rows. The remaining lower region off the flip is B − {s,f}, with f obtained by subtracting the two changing axes from the moving cell. In row h each change uses direction 3, so k(f) ≤ h−1 in all cases. Also k(f) ≥ 1. Thus f is a remaining black at level t−2, outside the forced corner. For y = r+e₃ the two choices of u give targets differing by just the flip through y and (a−1,b−1,h). This last flip can be completed because the record just reached has a tiling and both moving dominoes are specified.

**Normalize E.** There are now two unused O places. Slide either of them by one within its interval. The flip moves a row-1 cell x of E with fourth cell f = x−e₁−e₂. The other unused O takes care of the two bottom rows. The remaining lower region is again B − {s,f}. Thus all E choices can reach the same record. Reversing a second path restores r–y and reaches any other starting state. This proves connectivity of G. The argument permits different completions of the same record between consecutive links.

## Certificates and scope

From `code/stairs` run `python verify_rows.py`. It reads [logs/rows.bin](../code/stairs/logs/rows.bin), reconstructs the rows in (level,k) coordinates, verifies a perfect matching and checks the two directed searches for each passing pair. It uses only the standard library. [logs/verify_rows.txt](../code/stairs/logs/verify_rows.txt) records 105 passing pairs (t,w) through 80, 8 cases with m = 1 and w ≤ n, and 47 cases with w > n. The 105 pairs give 14,535 parameter choices (t,a,b,p) of STRIPS, by summing binom(w−1,2). These are symbolic consequences of the certificates. No enumeration of all exteriors is needed.

`python row_test.py` regenerates the certificates and [logs/rows.txt](../code/stairs/logs/rows.txt). It indexes a black row by u = (t−l)/2, v = u+k. Then 1 ≤ u ≤ v ≤ n+1, v ≥ 2 and u+v ≤ t. Its length is t−u−v+1. The row one level below it has one less cell. Within each (t,w) the file packs four two-bit neighbor choices per byte, least significant first, in the order of the table. Absent rows are skipped. The generator iterates the internal rows in increasing (u,v) order and then H by increasing k. Cases rejected by the bottom count require no bytes.

[logs/test_rows.txt](../code/stairs/logs/test_rows.txt) records direct tests of all row subsets for i+j through 12, actual lower matchings with both original and shuffled H, and a bottom-row failure. `python test_apex.py` checks projected moves by finding actual lower matchings, independently of the row graph. See [logs/apex.txt](../code/stairs/logs/apex.txt).

For each (t,w) passing the row test there are w−2 width splits. The numbers of possible omissions in rows 0 and 1 with an available exit are t+1 and binom(t,3)−binom(n,3). Indeed the three omissions would block all exits exactly if all three lie between a and t−b−1 inclusive. There are binom(n−1,q) choices of Q. Summing the products gives 42,894,674,092,340,157,908,829 tileable parameter choices through t = 80, as recorded in `logs/apex.txt`. The result about W applies whenever the complement tiles.

The unbounded question is whether the row test always passes for admissible w ≤ n and m ≥ 3. The full-box induction would still require other shapes of C and layers cut by walls.
