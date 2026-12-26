# Related work by others

These are the papers we used or checked. The PDFs are kept locally in `references/papers/`, named by arXiv number, and are excluded from git. Download a copy from arXiv with the links below.

## Statement of the problem

* **C. J. Klivans and N. C. Saldanha, *Domino tilings beyond 2D*, [arXiv:2507.22625](https://arxiv.org/abs/2507.22625) (2025).** A survey. Question 4.3 asks whether all tilings of the $[0,L]\times[0,M]\times[0,N]$ box are connected by flips and trits: "Even for these nicest of regions, the question of connectedness remains open." It says nothing specific about boxes with a side of length three. [EVERYBOX](../notes/EVERYBOX.md) answers the question.
* **J. Freire, C. J. Klivans, P. H. Milet and N. C. Saldanha, *On the connectivity of spaces of three-dimensional tilings*, [arXiv:1702.00798](https://arxiv.org/abs/1702.00798).** The main theorem: after refinement, two tilings are connected by flips and trits exactly when they have the same flux, and by flips alone when they also have the same twist. Section 10 (Final Remarks) asks whether refinement is needed for boxes, that is, whether flips and trits connect the tilings of a fixed box. It also notes that the $4\times4\times4$ box has tilings with the same twist that are not flip connected before refinement.
* **N. C. Saldanha, *Domino tilings of cylinders: connected components under flips and normal distribution of the twist*, Electron. J. Combin. 28(1) (2021) #P1.28, [arXiv:2007.09500](https://arxiv.org/abs/2007.09500).** Section 8 calls connectivity of boxes by flips and trits "the question which is easiest to formulate". The main results are about large heights: the twist is asymptotically normal, and for regular disks two tilings with equal twist are flip connected once extra vertical space is added.

## Known connected cases and tools

* **P. H. Milet and N. C. Saldanha, *Flip invariance for domino tilings of three-dimensional regions with two floors*, Discrete Comput. Geom. (2015), [doi:10.1007/s00454-015-9685-y](https://doi.org/10.1007/s00454-015-9685-y), [arXiv:1404.6509](https://arxiv.org/abs/1404.6509).** Introduces the trit and proves that flips and trits connect the tilings of a region with two identical floors. This covers every box with a side of length two.
* **P. H. Milet, *Domino tilings of three-dimensional regions*, Ph.D. thesis, [arXiv:1503.04617](https://arxiv.org/abs/1503.04617) (2015).** Proposition 3.12 is the two-floor (duplex) connectivity result cited in [HEIGHT3](../notes/HEIGHT3.md). The thesis also gives the combinatorial formula for the twist and its range in boxes.
* **P. H. Milet and N. C. Saldanha, *Domino tilings of three-dimensional regions: flips, trits and twists*, [arXiv:1410.7693](https://arxiv.org/abs/1410.7693).** Defines the twist, an integer flip invariant that a trit changes by $\pm1$, and proves its additivity properties.
* **W. P. Thurston, *Conway's tiling groups*, Amer. Math. Monthly 97 (1990) 757–773.** The planar height function and flip connectivity of simply connected planar regions. Our three-floor height reduces to it when the tiling is planar. Not on arXiv, so there is no local copy.
* **I. Hartarsky, L. Lichev and F. Toninelli, *Local dimer dynamics in higher dimensions*, [arXiv:2304.10930](https://arxiv.org/abs/2304.10930).** Answers a question of Freire, Klivans, Milet and Saldanha: every dimer configuration of the cube $[n]^3$ has an alternating cycle of length at most six, so no tiling of a cube is frozen under flips and trits. It does not prove connectivity.

## Flips with extra vertical space

These papers study flips alone, usually in tall cylinders $D\times[0,N]$. They do not settle connectivity of a fixed box under flips and trits.

* **N. C. Saldanha, *Domino tilings of cylinders: the domino group and connected components under flips*, [arXiv:1912.12102](https://arxiv.org/abs/1912.12102).** A rectangle $[0,L]\times[0,M]$ with $LM$ even is regular exactly when $\min(L,M)\ge3$: tilings with equal twist are flip connected after adding vertical space that depends only on the disk.
* **C. J. Klivans and N. C. Saldanha, *Domino tilings and flips in dimensions 4 and higher*, [arXiv:2007.08474](https://arxiv.org/abs/2007.08474).** The twist becomes $\mathbb{Z}/2$-valued, and all boxes except $[0,2]^3$ are regular.
* **R. de Marreiros, *3D domino tilings: irregular disks and connected components under flips*, [arXiv:2209.03109](https://arxiv.org/abs/2209.03109).** Bottlenecks often make a disk irregular, and then the largest flip component is exponentially small.
* **R. de Marreiros, *Domino tilings of three-dimensional cylinders: regularity of hamiltonian disks*, [arXiv:2406.11777](https://arxiv.org/abs/2406.11777).** Hamiltonian disks with narrow and small bottlenecks are regular.
* **G. L. D. Alencar, N. C. Saldanha and A. M. M. Vieira, *Slab tilings, flips and the triple twist*, [arXiv:2407.08684](https://arxiv.org/abs/2407.08684).** The analogous invariant for $2\times2\times1$ slabs.

## Search for related results

A web search in December 2026 found no other result on boxes with a side of length three, no claimed solution of the box question, and no other public code for it. A second search on 2026-12-26 again found no claimed solution of the box question. The earlier results in this repository for boxes with two sides in a finite list are in [PC4168](../notes/PC4168.md).
