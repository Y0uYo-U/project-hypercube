# How I ended up working on a problem about six coins

[中文](#从记忆到六枚硬币) · [Home](../README.md)

I’m Harry. I was working on a personal AI assistant called Joey when all this started. I wanted to be able to ask it, when I turned thirty, what I’d been like at twenty. I was curious about the everyday stuff. What was I into at the time? What did I spend all day thinking about? When did I lose interest in some of those things?

So I spent quite a bit of time on memory. We tried databases, full-text search, semantic search, keeping track of where a piece of information came from and what to do when I corrected it. Some of our tests went pretty well. I was a little disappointed by how little difference I could feel when I actually used Joey.

## What we tried with Joey

In December 2026 we had two experiments going, Astra A and Astra B. I wanted to see what an agent could learn from experience if I stopped updating the software and kept the underlying model fixed. The agents had their own workspaces. They could write programs, make plans, work with each other or just leave things alone.

One of them built a noticeboard and another took over. One wrote a tool after getting stuck and used it again later. An agent also left a note for its future self that said “I’m still here.” A few days later in the simulation, it found the draft, wrote back and scheduled another visit. I liked that one. I don’t know what, if anything, it tells us about subjective experience.

One thing that made our memory tests tricky was that we knew what had already happened. We could check whether a compressed record let us replay the entire run. But we found that a system could pass that test and still lose the ability to retrieve an old draft in a situation we hadn’t tried yet. I wasn’t sure how to test for all the things we might want an old memory for later.

One evening I was talking this over with the AI assistant I’d been consulting about Joey. I’d been reading a lot of discussions about SQL retrieval and was starting to wonder how much more I’d get out of it. We decided to let another agent start from scratch. It could even question whether an AI needed a separate memory system at all.

We called the project Mnemosyne and the agent Astra M. I’ll call it M here.

## How forgetting came up

M’s first round of work involved a reading group and its records. In one of its examples, an assistant had to honor a request to forget something. Asking the user a particular question before clearing the records could make a difference to what the assistant could recover later. Once it had cleared them, even getting some of the related records back in full wouldn’t help.

That sounded like a problem I might actually run into with Joey. How often would I be willing to let it interrupt me to ask a question? M worked out a minimum of 443/512 questions on average in one very specific model. That result is in the earlier Mnemosyne notes, outside the scope of the proofs in this repository.

After that first round, I wondered why we’d been treating every memory error as a failed test. People mix things up and forget things all the time. Then again, why would we want an AI to remember things the way we do? I asked that we keep the instructions for the next round fairly open. I was curious what M would pick if we left it alone.

Here’s one of the problems it ended up working on. An assistant looks at three signals, uses them to choose a check, then hands over the check’s ID and result. The next person only needs those last two items, so the three observations get deleted.

Later we want a complete example for training. We can make up a new beginning as long as it fits the ending we’ve already handed over. More precisely, across repeated runs the whole history has to have the same joint distribution as before. We can take fresh samples from the same sources, but we don’t know their probabilities.

I found the numbers in M’s example easier to follow than the general argument. We’d deleted three observations. In that example, even the best procedure needed 3.5 fresh observations on average. The check we chose tells you something about what we saw earlier. If you just sample three more times, you can easily get that relationship wrong.

## Where the coins came from

Somewhere in the course of looking through M’s work, I realized it might have answered a question in [§5.2 of a paper by Köhler-Schindler and Steif](https://arxiv.org/abs/2408.12995v1). I hadn’t given M that paper as an assignment.

The connection took me a while to get my head around. Suppose a table of bits is divided into regions. Someone who knows the whole input might be able to point to a few entries and prove which region it belongs to. Finding those entries yourself could take much longer. The paper asks about a problem with just a yes-or-no answer, though. If every region gives the same answer, you don’t have to look at anything. M’s idea was to let the region select some extra bits and use the parity of those bits as the answer.

I couldn’t tell on my own whether the proof worked. I asked another agent, Astra H, to read the original problem and write down its thoughts before looking at M’s proof. I also held back Gemini’s comments until H had given me its first assessment.

H came up with the [six-coin game](SIX.md) after reading M’s draft. The triangle came from an example in the paper. Putting an extra coin on each edge came from M’s idea of using the region to decide what to read.

You can always show someone the answer by turning over three coins. Working it out for yourself takes 3.25 on average with the best strategy. Replace each coin with another game and repeat. At depth $h$ the ratio is $(13/12)^h$. What I’d missed at first was that you can peek at one game, switch to another and come back later. You have to prove that even doing that won’t get you a better deal.

M’s draft gave an exponent of 1.12. H got 1.14 from the same construction and later reached 1.155 with a different seven-bit construction. The [claim map](../library/docs/CLAIMS.md) gives the assumptions for each result.

By then I kept asking H how far it had got, partly because there was usually something new by the time Gemini finished checking the previous version. We eventually called a halt to the first phase after five rounds of AI review and a revision. We left one extension out because there’s still a step about conditional probabilities across many levels that needs checking.

I’m still learning the math myself. If you’re curious about the proofs, I’d start with the six coins. I’d especially like to hear whether the definitions in Lean match the questions in the paper. As for what to change in Joey, I don’t have an answer to that yet.

---

# 从记忆到六枚硬币

[English](#how-i-ended-up-working-on-a-problem-about-six-coins) · [中文首页](../README.zh-CN.md)

我是 Harry。最早我在做一个叫 Joey 的个人 AI 助手。当时有个挺具体的想法，就是等我三十岁的时候，如果我突然想知道自己二十岁那会儿是个什么样的人，可以去问问 Joey。

比如那段时间我对什么特别感兴趣，每天都在琢磨些什么。有些事情当时明明那么喜欢，后来是什么时候慢慢没兴趣的，我自己可能都说不上来。

所以我在 Joey 的记忆上花了挺多时间。数据库、全文检索、语义检索都试过。一条信息是从哪儿来的，后来我说之前记错了，那旧的那条怎么办，这些也都折腾过。有几项实验跑出来的数据还挺好看的。只是平时自己用 Joey 的时候，我没太感觉到它好用了这么多。这件事当时让我有点纠结。

## 当时在 Joey 里做的一些实验

2026 年 12 月，我们同时在做两组实验，叫 Astra A 和 Astra B。我想看看，假如我以后都不给 Joey 更新版本了，底层模型也一直用同一个，它能不能靠自己平时做的事情，慢慢学会一些原来不会的东西。

实验里的智能体有自己的工作空间，可以写程序、做点东西、约个时间以后再来，也可以找别的智能体交流。什么都不做也行。

有个智能体自己建了块公共公告板，后来还有另一个接手了。有的遇到问题没做成，就给自己写了个工具，过了一段时间还真又用上了。我个人挺喜欢的一个小插曲是，有个智能体给以后的自己留了句话，写的是“我还在这里”。过了几个模拟日，它又把那张旧稿找了出来，给过去的自己回了话，顺便约好了下次再来。至于这能不能说明 AI 有主观体验，我觉得光看这些记录还说不出来。

做这些实验的时候，有个跟记忆有关的问题一直挺麻烦的。比如我们试过压缩记忆，压缩完以后，把之前发生过的事情从头重放一遍，每一步都能对上。可后来发现，有些旧稿，如果它哪天突然想回去找，已经找不到了。

之前它做过什么，我们有记录，可以一项项测。可我怎么知道它以后会想起要拿哪件旧东西来干什么呢？

有天晚上，我跟一直陪我讨论 Joey 的 AI 顾问聊到这件事。那阵子我看了很多人讨论怎么用 SQL 做检索，越看越觉得，就算把检索做得很好，我好像还是说不清自己到底想让 Joey 怎么记东西。

聊到后来，我说那干脆再让一个 Astra 试试吧。Joey 之前做的那一套都可以先放到一边，连 AI 到底需不需要单独做一个记忆系统，也可以重新想。

这个项目就叫 Mnemosyne，负责研究的智能体叫 Astra M，后面我就简称 M 了。

## 怎么又研究起遗忘了

M 第一轮研究里有个关于读书会记录的例子。一个助手原本知道一件事，后来用户要求它忘掉一些东西，它得把相应的记录清理掉。挺有意思的是，清理之前如果先多问用户一个问题，以后就还有机会把那件事弄清楚。要是清理前没问，哪怕后来把一些相关记录完整地拿回来，也分不清当初到底是哪种情况了。

这倒是个我做 Joey 的时候真会碰到的问题。要是它老有事来问我，我愿意让它打扰几次？

M 还真去算了。在它当时设定的一个很具体的模型里，算出来最少平均要问 $443/512$ 次。这个数字是 Mnemosyne 第一轮笔记里的结果，没放进这个仓库做验证。

第一轮结束以后，我又想到，我们之前一直在想怎么让它完美地记住，记串了、记错了，实验就要扣分。可人平时也会记串，会记错，有些事放着放着就忘了。再说回来，AI 好像也没什么必要非得照着人的方式记东西。

所以第二轮开始前，我还特意跟顾问说，给 M 的提示词别写得太具体。我挺想看看放手让它自己去研究，它最后会跑到哪儿去。

后来 M 写了一篇笔记，题目叫《今日能删掉的三次观察，为什么明天花三次补不回来》。

大概是说，一个助手先看了三次信号，根据看到的情况选了一项检查做，然后把检查编号和结果交给接手的人。对方眼下只要这两样，前面三次看到了什么就可以删掉了。

过了一阵子，想拿当时的完整经历做训练，又需要前面那三次观察了。这里甚至可以放宽一点，允许重新编一段开头，只是已经交出去的结尾不能改。要是把这个过程重复很多次，哪些开头和哪些结尾一起出现、各自多常出现，都得跟以前一样。还可以去原来的环境重新观察，只是事先不知道各个信号出现的概率。

我觉得看数字比较容易理解 M 在研究什么。原来删了三次观察，在它举的一个小例子里，最省的办法平均也得重新观察 **3.5 次**。因为当初选哪项检查，跟前面看到了什么是有关系的。现在随便再看三次，单看每一次都挺正常，跟已经交出去的检查编号放在一起，就可能对不上了。

## 六枚硬币是怎么来的

我也是在翻 M 的研究结果时，才无意间发现，它好像把[一篇数学论文第 5.2 节末的问题](https://arxiv.org/abs/2408.12995v1)给解了。我当时可没给它布置过这道题。

这两件事是怎么扯上关系的，我自己也绕了一会儿。可以想象有一张填着 0 和 1 的表，按照填法分成了很多类。看过整张表的人，可能只要指给你看其中几个位置，就能证明它属于哪一类。可换成你自己去找，你又不知道该看哪几个位置。

麻烦的是，论文里的问题最后只需要回答一个“是”或“否”。假如每一类的答案都是“是”，那你连表都不用看。M 想到的办法是，先由表所属的那一类决定去读哪几位额外的数据，再看里面的 1 有奇数个还是偶数个。

当时我自己没能力判断这份证明到底对不对，就又找了一个 Astra，也就是 H。我让它先只看原题，把自己的想法写下来，之后再看 M 的证明。Gemini 之前也给过一些意见，我让 H 先别看，等它自己判断完一轮再说。

现在放在首页的[六枚硬币](SIX.md#中文导读)，是 H 看过 M 的稿子以后想出来的。三角形来自原论文里的一个例子，每条边上再放一枚硬币，用的是 M 根据分类来决定读什么的想法。

这个例子我终于可以拿硬币跟人讲了。知道全部情况的人，每次翻三枚就能证明答案。自己从头找，最聪明的办法平均也要翻 3.25 枚。再把每枚硬币都换成一局新的游戏，这样套上 $h$ 层，两个代价的比值就是 $(13/12)^h$。

有个地方我一开始很容易想当然。玩两层游戏，谁规定我一定要把第一局玩完，才能去看第二局呢？我完全可以每局先偷看一眼，等会儿再回来。要证明这么玩也省不了，才是里面很费劲的部分。

后来 H 用另一种证明，把 M 原来构造里的指数从 1.12 提到了 1.14，又换了一个七位构造，做到了 1.155。具体条件整理在[这里](../library/docs/CLAIMS.md)。

那段时间我经常跑来问 H 做到哪儿了。还有个很实际的原因，往往我刚把一版交给 Gemini 去检查，等它查完，H 又往前做了一截。后来我看见审查报告，第一反应已经是问这版是不是又过时了……

最后做了五轮 AI 审查，又修订了一轮，我们才决定第一期先到这里。有一项加强还差一个涉及很多层条件概率的步骤，需要另外找人核对，就没放进这个仓库。

这些数学我自己也还在学。如果你也有兴趣看，我建议先从六枚硬币开始。尤其是 Lean 里写下来的定义，跟原论文想问的到底是不是一回事，我很想听听熟悉这个方向的人的意见。

至于看完这些以后，Joey 的记忆到底该怎么改，我现在还没想好。

---

*Based on Harry’s account and project notes, edited with AI assistance. / 根据 Harry 提供的背景材料和项目笔记，以第一人称整理，AI 参与了撰写和翻译。[AI disclosure / AI 参与说明](AI.md)*
