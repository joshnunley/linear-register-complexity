# Fastness of linear register programs and the price of missing a cut

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.1.0

**AI disclosure.** OpenAI Codex (GPT-6) contributed substantially to the mathematical arguments, formal proofs, examples and writing. Independent human verification and peer review are outstanding.

**Abstract.** A program reads its entire current state and overwrites one specified register at a time. Can nonlinear permutations shorten the computation of a linear automorphism? We prove that the same sequence of register writes works with linear permutations, allowing idle steps. This answers the fastness question for the general linear group. We also characterize schedules for singular linear maps, rectangular initializations and simultaneous writes. Each cut compares a dimension of required information with a dimension available for storage. Over a finite field the largest excess and the rank of the displacement outside the writable span determine the optimal success probability on uniform inputs. With an auxiliary alphabet of arbitrary size, a single message chosen at initialization attains the optimum even against programs that continually rewrite the message.

## 1. The two questions

**Theorem 1.** Let $K$ be any field and $A\in\mathrm{GL}_n(K)$. Allow idle writes. If a word of register names realizes $A$ by permutation instructions, the same word realizes $A$ by linear permutation instructions. The minimum lengths coincide even when instructions must change the state somewhere.

[Cameron, Fairbairn and Gadouleau, Conjecture 2.4](https://cjtcs.cs.uchicago.edu/articles/2014/7/cj14-07.pdf#page=8) ask this minimum-length question for prime fields. Their [matrix groups paper](https://cjtcs.cs.uchicago.edu/articles/2014/8/cj14-08.pdf#page=4) gives the finite-field formulation. Section 6 also proves additivity for products of linear permutations, a case of their Conjecture 2.5.

When a word fails, how much can it still compute correctly? Consider exchanging two three-bit blocks, writing the first block once and then the second once. At best eight of the 64 inputs succeed. A three-symbol memory raises this to 24. Eight symbols suffice for all inputs. Sections 7–11 give exact formulas for every schedule.

### Methodology

Joshua Nunley directed the research and requested formal verification. Codex developed the proofs from AI-assisted research notes, extended the results to arbitrary message sizes and interleaved products, wrote the Lean code and prepared the paper. Section 14 describes the checks and their limits.

<!-- page -->

## 2. What a cut can remember

Let $V,W$ be finite-dimensional vector spaces over $K$. For an input $x\in V$ the initial state is $Tx$ and the requested output is $Ax$, where $T,A:V\to W$ are linear. The program has no private state. A fixed list $U_1,\ldots,U_m$ of subspaces of $W$ prescribes the allowed changes. In slot $i$ it applies one function
$$
                    w\longmapsto w+h_i(w),\qquad h_i(w)\in U_i.
$$
The function can read the coordinates it overwrites. A linear program has linear $h_i$. The identity is legal. A whole block of registers can be written simultaneously by taking $U_i$ to be its coordinate span. In the group question every $U_i$ is a coordinate line and every update must be a permutation.

At the boundary after $j$ slots write
$$
 X_j=\sum_{i\le j}U_i,\qquad Y_j=\sum_{i>j}U_i,\qquad U=X_m.
$$
Two inputs whose difference is $z$ could reach a common state only if $Tz\in X_j$. If the outputs are attainable from that state, their difference belongs to $Y_j$. This suggests three spaces
$$
 C_j=T^{-1}X_j\cap A^{-1}Y_j,\quad
 H_j=A(C_j)=A(T^{-1}X_j)\cap Y_j,\quad B_j=X_j\cap Y_j.
$$
Here inverse images are preimages. We call $H_j$ the demand and $B_j$ the capacity space. It consists of the directions the past can write and the future can erase.

### A two-register exchange

Starting from $(x,y)$, the target is $(y,x)$. Consider two schedules. The pairs in the table are $(\dim H_j,\dim B_j)$.

| Schedule | Start | After 1 | After 2 | After 3 | Feasible |
| --- | --- | --- | --- | --- | --- |
| $1,2$ | $(0,0)$ | $(1,0)$ | $(0,0)$ | — | no |
| $1,2,1$ | $(0,0)$ | $(1,1)$ | $(1,1)$ | $(0,0)$ | yes |

The first schedule loses $x$ at the first write. The longer schedule can store $x+y$, then write $(x+y)-y$ into register 2, then subtract its new value from register 1. The two subtractions work over every field.

<!-- page -->

## 3. A characterization on every schedule

**Theorem 2 (cut criterion).** A linear program from $T$ to $A$ exists exactly when
$$
       (A-T)V\subseteq U,\qquad
       \dim H_j\le\dim B_j\quad(0\le j\le m).                 \tag{1}
$$
Over a finite field these same tests characterize computation by arbitrary functions of the current state. Testing and linear synthesis use polynomially many field operations in the dimensions and the schedule length, given bases of the slots.

**Necessity.** Summing all increments gives the image condition. Restrict the inputs to $C_j$. Every state at the cut belongs both to $X_j$, by the prefix, and to $Y_j$, by the suffix. The suffix must produce all of $H_j$ from states in $B_j$. For linear instructions its image on $B_j$ has dimension at most $\dim B_j$. For arbitrary instructions over $\mathbb F_q$, there are only $q^{\dim B_j}$ available states. These arguments include both endpoints.

In particular, $\ker T\subseteq\ker A$. Indeed if $Tx=0$ then $Ax\in U$ by the image condition. Thus $Ax\in H_0$, while $B_0=0$. By extending the induced linear map on $\operatorname{im}T$ we obtain a linear $R:W\to W$ with $RT=A$.

### Why the inequalities might suffice

For a first slot $Ku$, a linear write has the form
$$
              I+u\otimes\phi,\qquad w\longmapsto w+\phi(w)u.
$$
After it the new initial map is $T'=T+u\otimes f$ with $f=\phi T$. Any proposed $f$ vanishing on $\ker T$ can be used, by extension from $\operatorname{im}T$.

Deleting the first direction can lower a cut's capacity by one dimension. The important question is whether the same $f$ can lower every affected demand when needed. The next lemma supplies a single choice, including over the two-element field. Sections 4 and 5 prove sufficiency by induction. The empty list needs no instructions because (1) then implies $A=T$.

<!-- page -->

## 4. One functional for all cuts

**Lemma 3 (opposite flags).** Suppose $D_1\subseteq\cdots\subseteq D_m$ and $Y_1\supseteq\cdots\supseteq Y_m$ are subspaces of $W$. Some $g\in W^*$ is nonzero on each nonzero $D_j\cap Y_j$.

**Proof.** Process the indices backwards, starting with the zero form. Suppose the current form already works on all later indices. If it vanishes on a nonzero intersection at $j$, take a nonzero $z$ there. Choose a form $e$ taking value one on $z$ and vanishing on every later $Y_i$ missing $z$. Only the largest such $Y_i$ matters. Replace $g$ by $g+e$. Where $Y_i$ still contains $z$, we have $z\in D_i$ as well, so the new form takes value one there. Elsewhere it agrees with the old form on $Y_i$. This proves the lemma by induction.

### The first slot is a line

Assume $U_1=Ku$ with $u\ne0$. For an old cut $j\ge1$ let $X'_j=\sum_{2\le i\le j}U_i$. We need (1) for the tail starting at $T'$. Every write along $u$ gives
$$
        (T')^{-1}X'_j\subseteq T^{-1}X_j,\qquad H'_j\subseteq H_j.
$$
The suffix is unchanged. There are two cases.

**A forced value.** Suppose $u\notin Y_1$. Choose $c$ with $c(u)=1$ and $c(Y_1)=0$. Take $f=c(A-T)$, which factors through $T$ by Section 3. The image of $A-T'$ lies in $Y_1$, since $c$ extracts the coefficient of $u$ in $Ku\oplus Y_1$. Also $X'_j,Y_j\subseteq Y_1$. Thus $X_j\cap Y_j=X'_j\cap Y_j$, so the smaller demand still fits.

**A reusable direction.** Suppose $u\in Y_1$. The remaining image condition holds for every choice of $f$. We will use the form from Lemma 3 to supply the missing dimension where it matters.

<!-- page -->

## 5. Writing and reusing a direction

Choose $c$ with $c(u)=1$ vanishing on every $X'_j$ missing $u$. These spaces are nested, so extend the prescription from the largest one. Apply Lemma 3 to $D_j=A(T^{-1}X_j)$ and the suffixes $Y_j$, for $j\ge1$. Put
$$
      f=gA-cT,\qquad T'=T+u\otimes f.
$$
The actual instruction uses $\phi=gR-c$, since $RT=A$. When $u\in X'_j$ the capacity stays the same. Otherwise $T'x\in X'_j$ implies
$$
                 0=c(T'x)=c(Tx)+f(x)=g(Ax).
$$
Consequently $H'_j\subseteq H_j\cap\ker g$. A nonzero demand loses at least one dimension. The capacity loses at most one because $X'_j$ has codimension one in $X_j$. Zero demand needs no adjustment. This proves (1) for all the remaining cuts, including the new initial cut.

### Simultaneous writes

To prepend an arbitrary $U_1$ to a tail for which sufficiency holds, use induction on $\dim U_1$. Omit a zero slot. For a higher-dimensional slot choose a decomposition $U_1=L\oplus M$ with $L$ a line. Replace the slot by $L,M,L$.

All external cuts keep their two spaces. After the first $L$, the past is $L$ and the future still contains $L$. The demand lies in $R(L)$ by $A=RT$, so it fits. After $M$, compare with the original cut after $U_1$. The past $X=U_1$ is unchanged and the future grows from $Y$ to $Y'=Y+L$. Since $L\subseteq X$, capacity grows by exactly $\dim Y'-\dim Y$. Intersecting either future with the fixed $A(T^{-1}X)$ increases dimension by at most that much.

The refined schedule therefore passes (1). Prepend the last line to the original tail by the line case, then $M$ by the dimension induction, then the first line. Compose the three instructions into one linear update along $U_1$. This completes the proof of Theorem 2. Recursive expansion uses $2\dim U_1-1$ lines for a nonzero slot. Every choice uses bases, intersections, or linear systems of polynomial size.

<!-- page -->

## 6. Fastness and interleaving

Take $T=I$ on $K^n$ and $A$ invertible. Write $P,S$ for the register names in a prefix and its suffix. The image condition says that registers absent from the word have identity rows. For the cut, (1) reduces to
$$
                  \operatorname{rank} A_{P\setminus S,P}=|P\setminus S|.       \tag{2}
$$
Indeed the demand is the image under $A$ of inputs supported on $P$ with output zero outside $S$. Its dimension is $|P|$ minus the rank in (2), since rows outside $P\cup S$ already agree with the input. The capacity dimension is $|P\cap S|$.

**Proof of Theorem 1.** In a permutation program the state at each cut ranges over the entire register space. Outside $P$ it is still the input. On $P\setminus S$ it is already the output. Prescribe zero on the first set and arbitrary values on the second. This proves (2) without counting, including over infinite fields. Unvisited rows are unchanged. By Theorem 2 the same word has a linear realization. Every factor is a permutation since the product is invertible and all factors are square. Deleting identity instructions gives the minimum-length comparison in one direction, and inclusion gives the other. A word always exists. Two successive tours of all coordinates satisfy (2), since every cut has either the full suffix set or the full prefix set.

**Theorem 4 (interleaving).** Allow idle writes on each specified word. A word realizes $A\oplus A'$ by permutation instructions if and only if its projections to the two blocks realize $A$ and $A'$ separately. In particular minimum lengths add.

**Proof.** In every joint cut the row condition (2) splits into the two projected conditions by block diagonality. Every projected cut occurs as a projection of a cut. The unvisited rows also split. This proves the equivalence. Projecting any word gives two lengths summing to its length. Concatenating two shortest words attains that sum.

This proves the linear-permutation case of [Conjecture 2.5](https://cjtcs.cs.uchicago.edu/articles/2014/7/cj14-07.pdf#page=8). Its general formulation allows arbitrary permutations in the two blocks. Also, arbitrary updates on an infinite alphabet can encode several coordinates in one. For example, on the word $1,2,3,1$, encode all three inputs in register 1, then decode a swap of registers 2 and 3 before restoring 1. At the middle cut the demand has dimension two and the capacity one. This rules out a linear realization.

<!-- page -->

## 7. Distance to a realizable map

Return to arbitrary linear $T,A$ and write $n=\dim V$. Put
$$
\begin{aligned}
 D&=(A-T)^{-1}U, & d&=n-\dim D,\\
 k&=\max_j(\dim H_j-\dim B_j), & a&=\dim H_0.
\end{aligned}
$$
The endpoint cuts imply $0\le a\le k$. Every $C_j$ lies in $D$. Indeed $Tx\in X_j$ and $Ax\in Y_j$ imply $Ax-Tx\in U$. The number $d$ is the rank of the displacement after projection to $W/U$.

**Theorem 5.** If $F$ ranges over linear programs as maps $W\to W$, then
$$
                    \min_F\operatorname{rank}(A-FT)=d+k.
$$
No invertibility constraint is imposed on $F$.

**Lower bound.** Fix a program and let $L=\ker(A-FT)$. Then $L\subseteq D$. Restricting inputs to $L$ gives an exact computation, so $\dim A(C_j\cap L)\le\dim B_j$. The dimension formula gives
$$
 \dim H_j-\dim B_j
 \le \dim C_j-\dim(C_j\cap L)
 \le \dim D-\dim L.
$$
Maximize over $j$ and add $d$.

**Construction.** Start on $L=D$. All original demands remain unchanged. Given the current $L$, apply Lemma 3 to the increasing spaces $A(L\cap T^{-1}X_j)$ and decreasing spaces $Y_j$. Restrict once more to inputs in $L$ satisfying $g(Ax)=0$. Every nonzero current demand drops by one dimension, since its new value is the old demand intersected with $\ker g$. This costs at most one input dimension.

After at most $k$ such steps, (1) holds on the remaining $L$. Theorem 2 constructs a program correct on $L$, with instructions defined on all of $W$. Run that program on every input. The resulting error rank is at most $d+k$, proving equality. The construction uses polynomially many field operations. It never needs to decide whether the current input lies in $L$.

<!-- page -->

## 8. Nonlinear programs on uniform inputs

Now $K=\mathbb F_q$. The initial state is still $Tx$, with $x$ uniform on $V$. A success means that the entire final state equals $Ax$.

**Theorem 6.** The largest possible success count of a deterministic program using arbitrary update functions is
$$
                       q^{n-d-k}.
$$
A linear program attains it, so the optimal probability is $q^{-d-k}$.

**Proof.** A program from Theorem 5 succeeds on a subspace of dimension $n-d-k$. For the upper bound fix a cut and suppress the index $j$. Write $G$ for the set of successful inputs and $c(x)$ for the state at this cut. We construct an injection
$$
                        G\times H \longrightarrow D\times B.        \tag{3}
$$
For $h\in H$ choose $t(h)\in C$ with $At(h)=h$. For each $v\in D$ choose a point $b(v)$ in
$$
                       (Tv+X)\cap(Av+Y).
$$
This intersection is nonempty because $Av-Tv\in X+Y$. Given $(x,h)$ put $v=x+t(h)$ and send the pair to $(v,c(x)-b(v))$.

Since $x$ succeeds it belongs to $D$. Also $t(h)\in C\subseteq D$, so $v\in D$. The state $c(x)$ lies in both $Tx+X$ and $Ax+Y$. Shifting $x$ to $v$ changes these centers by vectors in $X$ and $Y$ respectively. Hence $c(x)-b(v)\in B$.

Given the pair on the right, recover $c(x)$ and run the deterministic suffix. This gives $Ax$, since $x$ was successful. Now $h=Av-Ax$ and $x=v-t(h)$. This proves (3). Counting yields
$$
                  |G|q^{\dim H}\le q^{n-d}q^{\dim B}.
$$
Use a cut attaining $k$.

No assumption on the distribution of intermediate states enters the injection. It works when $T$ is singular and even when the program maps the zero state to a nonzero one.

<!-- page -->

## 9. The exact value of one auxiliary message

Allow an alphabet $S$ with $N\ge1$ symbols. The initial message is a function of $Tx$. A fixed message may be read throughout the schedule. In a dynamic program every slot may also change it arbitrarily. The final message can be discarded.

**Theorem 7.** In either model the optimal number of successful inputs is
$$
                \boxed{\min\{N,q^{k-a}\}\,q^{n-d-k}}.             \tag{4}
$$
Thus every additional symbol provides the same gain up to the cap, including alphabet sizes between consecutive powers of $q$.

### Two upper bounds

Ignore intermediate constraints and allow the whole program to write $U$ at once. The input to that one step is $Tx$, so including memory still gives just a function of $Tx$. The initial demand has dimension $a$. Theorem 6 bounds the count by $q^{n-d-a}$.

For the other bound choose a cut attaining $k$. Collapse the prefix and suffix to two writes along $X$ and $Y$. This retains the total writable span and the critical cut. For each possible message value $i$ at that cut, define an ordinary two-write program. Its first write runs the original prefix from the initial state, returning the ordinary part of the cut state. Its second write runs the original suffix with cut message preset to $i$. Both changes lie in the specified spans, for every starting state.

Any success with cut message $i$ remains a success for this program. Theorem 6 gives at most $q^{n-d-k}$ successes per message. Sum over the $N$ choices and take the smaller of the two bounds.

### The construction in outline

Take the optimal linear agreement space $L$ from Theorem 5. We will use a message to identify one translate of $L$. The issue is that the program sees only $Tx$. The next page counts exactly how many translates can be distinguished from that information.

<!-- page -->

## 10. Translating a single linear program

Fix an optimal linear program $F$ and put $L=\ker(A-FT)$. Let
$$
         J=D\cap\ker T=C_0,\qquad J\cap L=J\cap\ker A.
$$
The image of $J$ under $A$ has dimension $a$. Therefore $\dim(J+L)=a+\dim L$. Choose a complement $M$ to $J+L$ inside $D$. Its dimension is
$$
          \dim M=(n-d)-(a+n-d-k)=k-a.
$$

Pick $r=\min\{N,q^{k-a}\}$ distinct vectors $t$ from $M$. The initial images $T(t+L)$ are pairwise disjoint. Indeed $T(t+x)=T(t'+x')$ for $x,x'\in L$ implies $t-t'+x-x'\in J$. Hence $t-t'\in M\cap(J+L)=0$. The encoder can identify the chosen translate from $Tx$ alone. Use any message on the remaining states.

For a message corresponding to $t$, prescribe offsets $b_0=Tt,\ b_m=At$ along the schedule with $b_i-b_{i-1}\in U_i$. Such offsets exist since $t\in D$. For each original instruction $F_i$ use
$$
                    w\longmapsto b_i+F_i(w-b_{i-1}).
$$
The change lies in $U_i$. On an input $t+x$ with $x\in L$, the final result is $At+F(Tx)=A(t+x)$. Thus $r$ disjoint translates contribute $r|L|$ successes. This proves (4).

### What survives loss at initialization?

For the two three-bit blocks in Section 1 we have $n=6$, $d=a=0$ and $k=3$. The second row below uses initial state $(x_1,x_2,x_3,x_4,0)$ and target $(x_3,x_4,x_1,x_2,x_5)$, on six input bits. Write the first two positions, then the last three. Here $d=0$, $k=3$, $a=1$.

| Successful inputs out of 64 | $N=1$ | $2$ | $3$ | $4$ | $5$ | $8$ |
| --- | --- | --- | --- | --- | --- | --- |
| Two full blocks | 8 | 16 | 24 | 32 | 40 | 64 |
| Fifth bit initially hidden | 8 | 16 | 24 | 32 | 32 | 32 |

<!-- page -->

## 11. Linear scratch and randomized programs

### A scratch space of dimension $s$

Adjoin $Z=K^s$, initially zero and required to end at zero. A dedicated first slot and last slot can change only $Z$. During the original word allow each slot to write into $U_i\times Z_0$, for any fixed $Z_0\le Z$. In particular the scratch can be read-only during the computation, or fully writable.

**Theorem 8.** Over every field the optimal linear error rank for the augmented problem is
$$
                  d+\max\{a,k-s\}.
$$
Over finite fields this also gives the optimal probability of success by Theorem 6. The program attaining the bound can always reset the scratch, even on failures.

**Proof.** Both maps now land in $W\times\{0\}$. The writable input space remains $D$. At an original cut the spans are $X_j\times Z$ and $Y_j\times Z$. The demand is $H_j\times\{0\}$ and the capacity gains $s$ dimensions. The two new outside cuts have deficits $a$ and zero. Apply Theorem 5. Append projection to $W\times\{0\}$ inside the final slot. It preserves every success and cannot increase the rank of the error.

In particular, when $(A-T)V\subseteq U$ and $\ker T\subseteq\ker A$, the minimum scratch size for zero error is $k$ scalars for linear programs. Over finite fields the same minimum holds for arbitrary programs.

### Every input at once

Work over a field of size $q$. An independent uniform seed from a finite nonempty set selects an entire program. Assume $d=0$. Randomize using a uniformly chosen $v\in V$. Translate an optimal fixed-message program by $v$ as in Section 10, choosing the initial message for $Tx-Tv$. On input $x$ the translated run succeeds exactly when the original program succeeds on $x-v$. That argument is uniform on $V$ for every fixed $x$.

Consequently the best worst-input success probability, optimizing also over the finite uniform seed space, is (4) divided by $q^n$. For the converse average over inputs and seeds in either order. Each deterministic seed has at most (4) successes, so some input meets at most that average. If $d>0$, an input outside $D$ always fails.

<!-- page -->

## 12. When pooling jobs saves rank

Consider two jobs on distinct spaces. Give them the same number of slots by inserting zero slots as needed. Initialize and request outputs by direct sums. At each time allow a simultaneous write in the direct sum of the two slot spaces. Both jobs' registers are readable.

Write $\delta_{i,j}=\dim H_{i,j}-\dim B_{i,j}$ for job $i$ at cut $j$. Keep these numbers signed. The minimum joint rank loss is
$$
                   d_1+d_2+\max_j(\delta_{1,j}+\delta_{2,j}).        \tag{5}
$$
Indeed all spaces in the cut test split as direct sums. This applies to $D$ as well. Theorem 5 gives (5). The joint loss equals the sum of the individual losses precisely when there is a common maximizing cut. Induction gives the sum formula for any finite collection of jobs.

### Staggered swaps

Take $r$ jobs, each on $r+1$ coordinates. Start with the identity and write the coordinates once in increasing order. Job $i$ wants to swap positions $i$ and $i+1$. The capacity is zero throughout, and its only nonzero demand has dimension one at cut $i$.

Alone each job loses rank one. Together they lose rank one in total. On independent uniform inputs the optimal joint success is $1/q$, compared with $q^{-r}$ for independent programs. One scratch scalar also suffices to compute all outputs exactly. Save the sum of the first members of the swapped pairs. At slot $i+1$ subtract the other members of that sum. Earlier jobs have them in their final positions and later jobs still have them in their original positions.

### A negative deficit

Job A wants a swap and writes register 1, register 2, then nothing. Job B writes its only register in slots 1 and 3, with target zero. Save A's first input in B during slot 1, restore it into A's second register at slot 2 and clear B at slot 3. That spare capacity contributes $-1$ at A's critical cut. The product theorem in Section 6 concerns invertible permutations with one register per step. Here a job can discard its initial value and the slots permit joint writes.

<!-- page -->

## 13. A common measurement and a confusion graph

Let $h=\max_j\dim H_j$, before subtracting the capacities. One quotient map $\pi:W\to K^h$ can be chosen injective on every $H_j$. To see this, apply Lemma 3, intersect the increasing spaces $A(T^{-1}X_j)$ with the kernel of the resulting form, and repeat. At each iteration every surviving nonzero intersection drops one dimension. The list of $h$ forms is injective on every original demand space. A space of dimension $h$ forces all $h$ measurements.

On $V$ join distinct inputs $x,y$ when $A(x-y)\ne0$ and $x-y\in C_j$ for some $j$. For $T=I$ and a single tour of the coordinates, these pairs have distinct outputs while at some cut both the already written output positions and the untouched input positions agree. This recovers the linear case of the [confusion graph of Bridoux, Definition 7](https://arxiv.org/pdf/1803.00438#page=5).

**Theorem 9.** Over $\mathbb F_q$ the clique and chromatic numbers are $q^h$, and the independence number is $q^{n-h}$. A maximum clique and a maximum independent set can both be linear.

**Proof.** At a maximizing cut, take a complement $C$ to $\ker A\cap C_j$ in $C_j$. It is a clique of dimension $h$. Color $x$ by $\pi Ax$. This separates every edge by the choice of $\pi$, so the clique size and the number of colors agree. The zero color class is a subspace of dimension $n-h$ containing no edge. For any independent set $I$, the sum map $C\times I\to V$ is injective. A collision with distinct first components makes the difference of the two second components a nonzero element of $C$, contradicting independence. This gives the matching upper bound.

For a coordinate tour with prefix $P$, the image of the subspace supported in $P$ has dimension $\operatorname{rank} A_{[n],P}$. Requiring the output to vanish on $P$ subtracts $\operatorname{rank} A_{P,P}$. Thus $h$ is the maximum difference of these ranks. For invertible $A$ it is the largest nullity of a prefix principal submatrix.

<!-- page -->

## 14. Verification and related work

The repository includes Lean source and reproducible examples. The table gives entry points to the main results. All statements use exact algebra.

| Result | Lean entry point |
| --- | --- |
| Fastness and addition | `Fastness.lean` and `Shuffle.lean` |
| Simultaneous slots | `CutCriterion.lean` |
| Exact rank and success | `BestRank.lean` and `OptimalSuccess.lean` |
| Arbitrary messages | `AlphabetOptimum.lean` |
| Scratch and randomization | `Reset.lean` and `Randomized.lean` |
| Pooling and coloring | `Pooling.lean` and `GraphCounts.lean` |

The group proof in Lean uses simultaneous prescriptions of unvisited inputs and finalized outputs directly. For the cut criterion it implements the subspace argument. The formal checks concern the mathematical theorems. The field-operation estimate, translation to matrix conventions and interpretation of published questions are written arguments. The Python synthesis code is tested independently of the proof checker.

The tests compare 27,136 binary two-register instances with unrestricted transition tables and 7,728 three-register permutation cases with exact searches. Additional checks replay the affine programs in Section 10 and test rectangular inputs over several fields. These computations are illustrations. No measured running time or case count enters a proof.

### References

P. J. Cameron, B. Fairbairn and M. Gadouleau. [Computing in permutation groups without memory](https://cjtcs.cs.uchicago.edu/articles/2014/7/cj14-07.pdf#page=8). Chicago J. Theor. Comput. Sci. 2014, article 7, pp. 7–8. Fastness and Conjectures 2.4–2.5.

P. J. Cameron, B. Fairbairn and M. Gadouleau. [Computing in matrix groups without memory](https://cjtcs.cs.uchicago.edu/articles/2014/8/cj14-08.pdf#page=4). Chicago J. Theor. Comput. Sci. 2014, article 8, §1 and Theorem 2.1. The latter gives the worst linear instruction count over finite fields.

S. Burckel, E. Gioan and E. Thomé. [Computation with no memory, and rearrangeable multicast networks](https://dmtcs.episciences.org/en/articles/638/download#page=18). DMTCS 16(1), 2014, pp. 121–142. Theorem 29 establishes the $2n-1$ palindrome in its ring setting.

M. Gadouleau and S. Riis. [Memoryless computation, new results, constructions, and extensions](https://arxiv.org/pdf/1111.6026#page=9). See Section 3.3 for counting and [Theorem 4](https://arxiv.org/pdf/1111.6026#page=13) for rearrangements of variables.

F. Bridoux. [Sequentialization and procedural complexity in automata networks](https://arxiv.org/pdf/1803.00438#page=5). arXiv:1803.00438, 2018. Definition 7 and Theorem 1 connect fixed-order sequentialization with coloring.
