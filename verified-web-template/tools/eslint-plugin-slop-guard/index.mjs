const slopGuardPlugin = {
  rules: {
    "no-use-effect": {
      meta: {
        type: "problem",
        docs: { description: "Disallow useEffect in UI components." },
        schema: [],
      },
      create(context) {
        return {
          CallExpression(node) {
            if (node.callee.type === "Identifier" && node.callee.name === "useEffect") {
              context.report({ node, message: "useEffect is forbidden by slop-guard." });
            }
            if (
              node.callee.type === "MemberExpression" &&
              node.callee.property.type === "Identifier" &&
              node.callee.property.name === "useEffect"
            ) {
              context.report({ node, message: "React.useEffect is forbidden by slop-guard." });
            }
          },
        };
      },
    },
    "no-raw-timers": {
      meta: {
        type: "problem",
        docs: { description: "Disallow setTimeout/setInterval in UI." },
        schema: [],
      },
      create(context) {
        return {
          CallExpression(node) {
            if (
              node.callee.type === "Identifier" &&
              (node.callee.name === "setTimeout" || node.callee.name === "setInterval")
            ) {
              context.report({
                node,
                message: `${node.callee.name} is forbidden in UI by slop-guard.`,
              });
            }
          },
        };
      },
    },
    "no-comments": {
      meta: {
        type: "problem",
        docs: { description: "Disallow stale comments in UI code." },
        schema: [],
      },
      create(context) {
        return {
          Program() {
            for (const comment of context.sourceCode.getAllComments()) {
              context.report({
                loc: comment.loc,
                message: "Comments are forbidden in packages/ui/src.",
              });
            }
          },
        };
      },
    },
  },
};

export default slopGuardPlugin;
